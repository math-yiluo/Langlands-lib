import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.ParameterBaseChange
import Langlands.GroupScheme.Lie.VectorBaseChange

/-! # Comparing the cameral defect across a change of ground scheme -/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme

universe u v w z

namespace Langlands.Ngo.Hitchin

set_option maxHeartbeats 500000 in
/-- Under a cartesian change of curve and reindexing of the characteristic
parameter, the split cameral family over the regular base is an equivariant
pullback. Both constructions of the defect agree on geometric points and
on all scheme points of the changed regular base. -/
def CameralDeltaBaseChangeStatement : Prop :=
  ∀ {B₀ B : Scheme.{u}} (X₀ : Over B₀) (X : Over B)
    [Smooth X₀.hom] [QuasiCompact X₀.hom] [Smooth X.hom]
    {b : B ⟶ B₀} {q : X.left ⟶ X₀.left} (h : IsPullback q X.hom X₀.hom b)
    {A₀ : Over B₀} {A : Over B} (f : (Over.map b).obj A ⟶ A₀)
    {T₀ C₀ : Over X₀.left} (π₀ : T₀ ⟶ C₀) [IsFinite π₀.left]
    (rs₀ : C₀.left.Opens) (a₀ : Parameter X₀ C₀ A₀)
    {G₀ : GroupScheme X₀.left} (σ₀ : SchemeAction G₀ T₀) (hπ₀ : σ₀.IsInvariant π₀)
    {W : Type v} [Group W] [Finite W] {D : Type w} [Group D] [Finite D] {φ : D →* MulAut W}
    {P₀ : Over X₀.left} [IsFinite P₀.hom] (F₀ : DeckSections P₀ G₀ φ)
    {L : Type z} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : SemidirectProduct W D φ →* (L ≃ₗ[ℤ] L)),
    let c : ((Over.pullback q).obj C₀).left ⟶ C₀.left := pullback.fst C₀.hom q
    let rs := c ⁻¹ᵁ rs₀
    let a := changedParameter h f a₀
    let π := (Over.pullback q).map π₀
    let σ := Lie.pullAction q σ₀
    let P := (Over.pullback q).obj P₀
    let F := F₀.pullback q
    ∀ r : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left,
      IsPullback r (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left f.left →
      ∃ hπ : σ.IsInvariant π,
        let Y₀ := splitCameralFamily X₀ rs₀ a₀ π₀ P₀
        let Y := splitCameralFamily X rs a π P
        let α₀ := splitCameralFamilyAction X₀ rs₀ a₀ σ₀ π₀ hπ₀ P₀ F₀
        let α := splitCameralFamilyAction X rs a σ π hπ P F
        let Δ₀ := cameralDelta X₀ rs₀ a₀ σ₀ π₀ hπ₀ P₀ F₀ κ
        let Δ := cameralDelta X rs a σ π hπ P F κ
        (∃ p : Y.left ⟶ Y₀.left, IsPullback p Y.hom Y₀.hom r ∧
          ∀ g, (α g).asIso.hom.left ≫ p = p ≫ (α₀ g).asIso.hom.left) ∧
        (∀ (K : Type u) [Field K] [IsAlgClosed K]
          (t : Spec (CommRingCat.of K) ⟶ (regularBase X rs a).left),
          Δ K t = Δ₀ K (t ≫ r)) ∧
        ∀ x : (regularBase X rs a).left,
          deltaAtPoint (regularBase X rs a).left Δ x =
            deltaAtPoint (regularBase X₀ rs₀ a₀).left Δ₀ (r x)

end Langlands.Ngo.Hitchin
