import Langlands.BaseChange.Unitary.SimilitudeFinitePlacePatches

/-! # The stable base class of a twisted orbit -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

/-- The nonempty fibres are parametrized by stable classes, and each consists
of whole rational twisted conjugacy classes. -/
structure SimilitudeFibreRelation {S X : Type} [Group X] (θ : X →* X)
    (s : S → S → Prop) (p : S → X → Prop) : Prop where
  same : ∀ {g h}, s g h → p g = p h
  invariant : ∀ {g x y}, p g x → IsTwistedConjugate ⊤ θ x y → p g y
  unique : ∀ {g h x}, p g x → p h x → s g h

private theorem conjugate_map {X Y : Type} [Group X] [Group Y] (f : X →* Y) {x y : X}
    (h : IsTwistedConjugate ⊤ (MonoidHom.id _) x y) :
    IsTwistedConjugate ⊤ (MonoidHom.id _) (f x) (f y) := by
  obtain ⟨a, _, ha⟩ := h
  refine ⟨f a, trivial, ?_⟩
  change a⁻¹ * x * a = y at ha
  change (f a)⁻¹ * f x * f a = f y
  rw [← ha, map_mul, map_mul, map_inv]

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

local notation "P" => CommAlgCat.of k F
local notation "Q" => CommAlgCat.of k (AlgebraicClosure F)
local notation "lift" => geometricPointMap (k := k) (F := F)

theorem similitudeOrdinaryFibreRelation :
    SimilitudeFibreRelation (MonoidHom.id (G.affinePoints P))
      SimilitudeStablyConjugate SimilitudeStablyConjugate := by
  constructor
  · intro g h hgh
    exact funext fun _ => propext ⟨IsTwistedConjugate.trans (IsTwistedConjugate.symm hgh),
      IsTwistedConjugate.trans hgh⟩
  · intro g x y hx hxy
    exact IsTwistedConjugate.trans hx (conjugate_map (lift G) hxy)
  · intro g h x hx hy
    exact IsTwistedConjugate.trans hx (IsTwistedConjugate.symm hy)

private theorem normFibreRelation (j : G ⟶ H) (τ : Aut H) (d : ℕ)
    (hp : ∀ x, ((H.affinePointsTarget τ.asIso.hom P)^[d]) x = x)
    (r : H.affinePoints Q →* G.affinePoints Q)
    (hr : ∀ x, r (G.affinePointsTarget j Q x) = x) :
    SimilitudeFibreRelation (H.affinePointsTarget τ.asIso.hom P)
      SimilitudeStablyConjugate (IsSimilitudeStableNorm j τ d) := by
  constructor
  · intro g h hgh
    have he := conjugate_map (G.affinePointsTarget j Q) hgh
    rw [← geometricPointMap_target, ← geometricPointMap_target] at he
    exact funext fun _ => propext ⟨fun hx => IsTwistedConjugate.trans hx he,
      fun hx => IsTwistedConjugate.trans hx he.symm⟩
  · rintro g x y hx ⟨a, _, ha⟩
    let θ := H.affinePointsTarget τ.asIso.hom P
    change twistedConj θ a x = y at ha
    have hn : IsTwistedConjugate ⊤ (MonoidHom.id _)
        (similitudeOrderedNorm θ d x) (similitudeOrderedNorm θ d y) := by
      refine ⟨a, trivial, ?_⟩
      rw [← ha, similitudeOrderedNorm_twistedConj_iterate, hp]
      rfl
    exact IsTwistedConjugate.trans (conjugate_map (lift H) hn).symm hx
  · intro g h x hx hy
    have he := conjugate_map r (IsTwistedConjugate.trans (IsTwistedConjugate.symm hx) hy)
    rw [geometricPointMap_target, geometricPointMap_target, hr, hr] at he
    exact he

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "W" => weilGroup k L G
local notation "J" => AffineWeil.unit k L G

/-- A choice of embedding into the algebraic closure provides a retraction of
 the diagonal on geometric points. Thus a twisted orbit determines at most one
 stable class downstairs. -/
theorem similitudeTwistedFibreRelation (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d) :
    SimilitudeFibreRelation (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom P)
      SimilitudeStablyConjugate (IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d) := by
  let Ω := AlgebraicClosure F
  let f : L →ₐ[k] Ω := IsAlgClosed.lift
  let p : L ⊗[k] Ω →ₐ[k] Ω := Algebra.TensorProduct.lift f (AlgHom.id k Ω)
    (fun _ _ => Commute.all _ _)
  let r := (G.affinePointMap (CommAlgCat.ofHom p)).comp
    (AffineWeil.unitGroundPointsEquiv k L G Q).toMonoidHom
  refine normFibreRelation J (unitGaloisAut k L G σ) d ?_ r ?_
  · intro x
    rw [unitGaloisAut_hom, unitGalois_iterate, hσ.pow_eq_one, unitGaloisAction_one,
      affinePointsTarget_identity]
    rfl
  · intro x
    let a : Ω →ₐ[k] L ⊗[k] Ω := Algebra.TensorProduct.includeRight
    have hid : CommAlgCat.ofHom a ≫ CommAlgCat.ofHom p = 𝟙 Q := by
      ext z
      change p (1 ⊗ₜ[k] z) = z
      simp [p]
    unfold r
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AffineWeil.unitGroundPointsEquiv_unit]
    change G.affinePointMap (CommAlgCat.ofHom p) (G.affinePointMap (CommAlgCat.ofHom a) x) = x
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp, hid, affinePointMap_id]
    rfl

end Langlands.BaseChange.Unitary
