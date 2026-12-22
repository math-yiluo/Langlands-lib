import Langlands.Endoscopy.Weighted.DiagramMatchingGalois

/-! # Descent of the five pinned actions along an ambient diagram transport -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard CentralProjection LocalDuality Langlands.Ngo LieTorusTwist
open Langlands.LinearAlgebra.RootDatumEllipticDescent DiagramParameter
open scoped _root_.CategoryTheory.MonObj

namespace DiagramTransport

private theorem trivial_of_weyl {Q : BasedDatum.{0,0,0}} (w : Q.datum.weylGroup)
    {a : Q.datum.Aut} (ha : a ∈ basedAutomorphisms Q.datum Q.base)
    (h : ∀ y, (w.val * a).coweightEquiv.symm y = y) : a = 1 := by
  have he : w.val * a = 1 := by
    apply RootPairing.Equiv.coweightHom_injective Q.datum
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    change (w.val * a).coweightEquiv y = y
    have hy := h y
    rw [LinearEquiv.symm_apply_eq] at hy
    exact hy.symm
  have hw : a ∈ Q.datum.weylGroup := by
    rw [show a = w.val⁻¹ by rw [← inv_mul_cancel_left w.val a, he, mul_one]]
    exact inv_mem w.property
  exact congrArg Subtype.val (weyl_eq_one_of_mem_based Q.base ⟨a, hw⟩ ha)

/-- An identity lift forces each based action to be trivial. -/
theorem based_trivial {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
    {P : DiagramRootTable T} {C : DiagramAmbient P H G}
    {a : A.datum.Aut} {b : B.datum.Aut} {d : D'.datum.Aut} {h : H.datum.Aut} {g : G.datum.Aut}
    (r : DiagramTransport C a b d h g) (hr : ∀ y, r.lift y = y)
    (ha : a ∈ basedAutomorphisms A.datum A.base) (hb : b ∈ basedAutomorphisms B.datum B.base)
    (hd : d ∈ basedAutomorphisms D'.datum D'.base) (hh : h ∈ basedAutomorphisms H.datum H.base)
    (hg : g ∈ basedAutomorphisms G.datum G.base) :
    a = 1 ∧ b = 1 ∧ d = 1 ∧ h = 1 ∧ g = 1 := by
  have q (x : D'.Y) : (r.w'.val * d).coweightEquiv.symm x = x := by
    obtain ⟨y, rfl⟩ := T.quotient.onto x
    rw [← r.quotient, hr]
  have u (x : H.Y) : (r.wH.val * h).coweightEquiv.symm x = x := by
    apply C.h.injective
    apply T.inj_f
    rw [← r.endoscopic, hr]
  refine ⟨trivial_of_weyl (Q := A) r.w₁ ha ?_, trivial_of_weyl (Q := B) r.w₂ hb ?_,
    trivial_of_weyl (Q := D') r.w' hd q, trivial_of_weyl (Q := H) r.wH hh u,
    trivial_of_weyl (Q := G) r.wG hg ?_⟩
  · intro x
    apply T.inj₁
    rw [← r.first, q]
  · intro x
    apply T.inj₂
    apply C.h.symm.injective
    rw [← r.second, u]
  · intro x
    apply C.inj_g
    rw [← r.fixed, hr]

end DiagramTransport

namespace DiagramLieData

variable {F L K : Type} [Field F] [NormedField L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K] [IsGalois F K]
  {m a h b g : DiagramPinned F K} (X : DiagramLieData m a h b g)
  {S T₀ : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The ambient action induces the root chart action on the fixed torus
    and can be used as the lift in the absolute diagram transports. -/
structure PinnedTransport (R : DiagramRootChart X.C L S) where
  ambient : (L ≃ₐ[F] L) →* X.D.datum.Aut
  compatible : ∀ τ : K ≃ₐ[F] K, ∃ r : DiagramTransport X.C
    (pinningStar a.pin τ).val (pinningStar b.pin τ).val (pinningStar m.pin τ).val
    (pinningStar h.pin τ).val (pinningStar g.pin τ).val,
    ∀ y, r.lift y = (ambient (galoisMap F L K τ)).coweightEquiv.symm y
  fixed : ∀ σ z, (ambient σ).coweightEquiv.symm (X.C.g z) = X.C.g (R.act σ z)

namespace PinnedTransport

variable {X} {R : DiagramRootChart X.C L S} (V : X.PinnedTransport R)

omit [IsGalois F K] in
include V in
theorem kernel (τ : K ≃ₐ[F] K) (hτ : τ ∈ (galoisMap F L K).ker) :
    (pinningStar a.pin τ).val = 1 ∧ (pinningStar b.pin τ).val = 1 ∧
    (pinningStar m.pin τ).val = 1 ∧ (pinningStar h.pin τ).val = 1 ∧
    (pinningStar g.pin τ).val = 1 := by
  obtain ⟨r, hr⟩ := V.compatible τ
  refine r.based_trivial ?_ (pinningStar a.pin τ).property (pinningStar b.pin τ).property
    (pinningStar m.pin τ).property (pinningStar h.pin τ).property (pinningStar g.pin τ).property
  intro y
  rw [hr, MonoidHom.mem_ker.mp hτ, map_one, LinearEquiv.symm_apply_eq]
  rfl

private def descend (d : DiagramPinned F K)
    (hk : ∀ τ ∈ (galoisMap F L K).ker, (pinningStar d.pin τ).val = 1) :
    (L ≃ₐ[F] L) →* d.datum.datum.Aut :=
  (galoisMap F L K).liftOfRightInverseAux _
    (Function.rightInverse_surjInv (DiagramPinned.restriction_surjective F L K))
    ((basedAutomorphisms d.datum.datum d.datum.base).subtype.comp (pinningStar d.pin))
    (fun {τ} hτ => hk τ hτ)

private theorem descend_apply (d : DiagramPinned F K)
    (hk : ∀ τ ∈ (galoisMap F L K).ker, (pinningStar d.pin τ).val = 1) (τ : K ≃ₐ[F] K) :
    descend d hk (galoisMap F L K τ) = (pinningStar d.pin τ).val :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

variable {s : X.D.Y →+ Additive ℂˣ}
  (hθ : X.T.θ.indexEquiv '' X.D.simple = X.D.simple)
  (hs : ∀ σ i, i ∈ X.D.simple → s (orbitSum (D := X.D) X.T.θ i) =
    s ((V.ambient σ).coweightEquiv.symm (orbitSum (D := X.D) X.T.θ i)))

/-- Descend the based actions, keeping a common ambient lift. -/
def actions : DiagramMatchingTori.Actions R s := by
  let A₁ := descend (L := L) a (fun τ hτ => (V.kernel τ hτ).1)
  let A₂ := descend (L := L) b (fun τ hτ => (V.kernel τ hτ).2.1)
  let D := descend (L := L) m (fun τ hτ => (V.kernel τ hτ).2.2.1)
  let H := descend (L := L) h (fun τ hτ => (V.kernel τ hτ).2.2.2.1)
  let G := descend (L := L) g (fun τ hτ => (V.kernel τ hτ).2.2.2.2)
  have exists_tr (σ : L ≃ₐ[F] L) :
      ∃ r : DiagramTransport X.C (A₁ σ) (A₂ σ) (D σ) (H σ) (G σ),
        ∀ y, r.lift y = (V.ambient σ).coweightEquiv.symm y := by
    obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
    unfold A₁ A₂ D H G
    rw [descend_apply, descend_apply, descend_apply, descend_apply, descend_apply]
    exact V.compatible τ
  choose r hr using exists_tr
  refine ⟨A₁, A₂, D, H, G, ?_, r, V.ambient, hr, ?_, hθ, hs⟩
  · intro σ
    obtain ⟨τ, rfl⟩ := DiagramPinned.restriction_surjective F L K σ
    unfold H
    rw [descend_apply]
    exact (pinningStar h.pin τ).property
  · exact fun σ z => (hr σ _).trans (V.fixed σ z)

variable {U : LieTorusTwist X.E (L ≃ₐ[F] L)} {Z : U.Coordinates T₀}
  (B₀ : DiagramMatchingTori R Z)

/-- The Lie Galois datum formed directly from the pinned diagram. -/
def galois : DiagramLieGalois R U s :=
  B₀.galois (V.actions hθ hs)

/-- The barred action of this datum is the actual star action on restriction. -/
theorem barred (τ : K ≃ₐ[F] K) :
    (V.galois hθ hs B₀).b (galoisMap F L K τ) = (pinningStar h.pin τ).val :=
  descend_apply h (fun τ' hτ' => (V.kernel τ' hτ').2.2.2.1) τ

end PinnedTransport
end DiagramLieData
end Langlands.Endoscopy.Weighted
