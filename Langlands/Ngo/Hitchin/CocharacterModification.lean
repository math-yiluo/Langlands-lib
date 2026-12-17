import Langlands.GroupScheme.TorsorModification
import Langlands.Ngo.Hitchin.PicardProduct
import Mathlib.LinearAlgebra.RootSystem.Defs

/-! # Cocharacter transitions in a split chart at a marked point -/

noncomputable section
universe u v w z

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- The zero scheme of `t` is the specified subscheme, tested on all schemes. -/
def CutsOut {S D : Scheme.{u}} (d : S ⟶ D) (t : Γ(D, ⊤)) : Prop :=
  ∀ (Y : Scheme.{u}) (f : Y ⟶ D), f.appTop t = 0 ↔ ∃ l : Y ⟶ S, l ≫ d = f

theorem CutsOut.pullback {S D S' D' : Scheme.{u}} {d : S ⟶ D} {t : Γ(D, ⊤)}
    (h : CutsOut d t) {d' : S' ⟶ D'} {b : S' ⟶ S} {a : D' ⟶ D}
    (sq : IsPullback d' b a d) : CutsOut d' (a.appTop t) := by
  intro Y f
  change (f ≫ a).appTop t = 0 ↔ _
  rw [h]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨sq.lift f l hl.symm, sq.lift_fst _ _ _⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l ≫ b, by rw [Category.assoc, Category.assoc, sq.w]⟩

variable {M : Type v} [AddCommGroup M] {I : Type w} {N : Type z} [AddCommGroup N]
  (P : RootDatum I M N) {S : Scheme.{u}} {G : GroupScheme S} {U D K : Over S}
  (i : K ⟶ U) (j : K ⟶ D)
  (ev : (K ⟶ G.X) ≃* (Multiplicative M →* Γ(K.left, ⊤)ˣ)) (u : Γ(K.left, ⊤)ˣ)

/-- Evaluate a cocharacter at `u`, and return to the given group through its chart. -/
def cocharacterTransition (ν : N) : K ⟶ G.X :=
  ev.symm (MonoidHom.mk' (fun χ => u ^ (P.toPerfPair χ.toAdd ν)) (by
    intro χ ψ
    rw [toAdd_mul, map_add, LinearMap.add_apply, zpow_add]))

@[simp] theorem eval_cocharacterTransition (ν : N) (χ : M) :
    ev (cocharacterTransition P ev u ν) (Multiplicative.ofAdd χ) = u ^ (P.toPerfPair χ ν) := by
  rw [cocharacterTransition, ev.apply_symm_apply]
  rfl

theorem cocharacterTransition_eq_iff (ν : N) (g : K ⟶ G.X) :
    g = cocharacterTransition P ev u ν ↔
      ∀ χ : M, ev g (Multiplicative.ofAdd χ) = u ^ (P.toPerfPair χ ν) := by
  constructor
  · rintro rfl χ
    exact eval_cocharacterTransition P ev u ν χ
  · intro hg
    apply ev.injective
    apply MonoidHom.ext
    intro χ
    exact (hg χ.toAdd).trans (eval_cocharacterTransition P ev u ν χ.toAdd).symm

theorem cocharacterTransition_add (ν ν' : N) :
    cocharacterTransition P ev u (ν + ν') =
      cocharacterTransition P ev u ν * cocharacterTransition P ev u ν' := by
  symm
  apply (cocharacterTransition_eq_iff P ev u _ _).mpr
  intro χ
  rw [map_mul, MonoidHom.mul_apply, eval_cocharacterTransition, eval_cocharacterTransition,
    map_add, zpow_add]

/-- Compatibility with any change of test and group identification respecting the charts. -/
theorem cocharacterTransition_map {S' : Scheme.{u}} {G' : GroupScheme S'} {K' : Over S'}
    (ev' : (K' ⟶ G'.X) ≃* (Multiplicative M →* Γ(K'.left, ⊤)ˣ))
    (f : K'.left ⟶ K.left) (φ : (K ⟶ G.X) → (K' ⟶ G'.X))
    (hφ : ∀ g χ, ev' (φ g) (Multiplicative.ofAdd χ) =
      Units.map f.appTop.hom.toMonoidHom (ev g (Multiplicative.ofAdd χ))) (ν : N) :
    φ (cocharacterTransition P ev u ν) =
      cocharacterTransition P ev' (Units.map f.appTop.hom.toMonoidHom u) ν := by
  apply (cocharacterTransition_eq_iff P ev' _ _ _).mpr
  intro χ
  rw [hφ, eval_cocharacterTransition, map_zpow]

/-- The frame near the mark is translated by the cocharacter evaluated at the
parameter on the punctured neighborhood. -/
def IsCocharacterModification (ν : N) (Q : FppfTorsor G) : Prop :=
  FppfTorsor.IsModification i j (cocharacterTransition P ev u ν) Q

variable {P i j ev u}

theorem IsCocharacterModification.product [IsCommMonObj G.X] {ν ν' : N} {Q R : FppfTorsor G}
    (hQ : IsCocharacterModification P i j ev u ν Q)
    (hR : IsCocharacterModification P i j ev u ν' R) (B : FppfTorsor.ContractedProduct Q R) :
    IsCocharacterModification P i j ev u (ν + ν') B.Q := by
  obtain ⟨s, t, ht⟩ := hQ
  obtain ⟨s', t', ht'⟩ := hR
  refine ⟨lift s s' ≫ B.q, lift t t' ≫ B.q, ?_⟩
  rw [← Category.assoc, comp_lift, ht, ht', B.smul_left, B.smul_right,
    cocharacterTransition_add, mul_smul, ← Category.assoc, comp_lift]

section Components

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (H : CommGroupScheme X.left)
  [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  {U D K : Over X.left} (i : K ⟶ U) (j : K ⟶ D) [IsOpenImmersion U.hom] [Etale D.hom]
  (P : RootDatum I M N) (ev : (K ⟶ H.X) ≃* (Multiplicative M →* Γ(K.left, ⊤)ˣ))
  (u : Γ(K.left, ⊤)ˣ)

/-- On a fixed Nisnevich square, gluing determines a unique additive map of
cocharacters to components, characterized on every representative. -/
theorem existsUnique_cocharacterClass (h : FppfTorsor.TorsorModificationStatement.{u})
    (sq : IsPullback i.left j.left U.hom D.hom)
    (ho : IsIso (Limits.pullback.snd D.hom
      (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι)) :
    ∃! c : N →+ picardComponents X H,
      ∀ ν : N, ∀ Q : FppfTorsor H.toGrp,
        IsCocharacterModification P i j ev u ν Q → c ν = picardClass X H Q := by
  have hi : IsOpenImmersion (𝟙 H.X.left) := inferInstance
  have gl := @h X.left H.toGrp H.toGrp (𝟙 _) _ _ hi _ U D K i j _ _ sq ho
  have hex (ν : N) : ∃ Q : FppfTorsor H.toGrp, IsCocharacterModification P i j ev u ν Q :=
    (gl (cocharacterTransition P ev u ν)).1
  choose Q hQ using hex
  let c := fun ν => picardClass X H (Q ν)
  have hc (ν : N) (R : FppfTorsor H.toGrp) (hr : IsCocharacterModification P i j ev u ν R) :
      c ν = picardClass X H R := by
    obtain ⟨s, t, ht⟩ := hQ ν
    obtain ⟨s', t', ht'⟩ := hr
    obtain ⟨e, _⟩ := ((gl _).2.1 (Q ν) R s t s' t' ht ht').exists
    exact picardClass_hom X H e
  have hadd (ν ν' : N) : c (ν + ν') = c ν + c ν' := by
    let B := picardProduct X H (Q ν) (Q ν')
    exact (hc _ _ ((hQ ν).product (hQ ν') B)).trans (picardClass_product X H B)
  refine ⟨AddMonoidHom.mk' c hadd, hc, ?_⟩
  intro d hd
  exact AddMonoidHom.ext fun ν => hd ν (Q ν) (hQ ν)

end Components

end Langlands.Ngo.Hitchin
