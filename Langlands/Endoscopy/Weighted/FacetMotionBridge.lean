import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.Endoscopy.Weighted.FacetAcross
import Langlands.Endoscopy.Weighted.FacetTestPair
import Langlands.Endoscopy.Weighted.FacetCarryingLattices

/-! # Carrying elements and the trivial recharting -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

namespace Chart

/-- The adjoint action of a rational point on the rational Lie algebra, as an additive
equivalence. -/
def rationalAdjointEquiv (C : Chart R P) (n : rationalPoints C.G) :
    RationalLie.Space C.G ≃+ RationalLie.Space C.G where
  toFun X := n • X
  invFun X := n⁻¹ • X
  left_inv X := inv_smul_smul n X
  right_inv X := smul_inv_smul n X
  map_add' X Y := rationalAdjoint_add n X Y

/-- Recharting by the unit point leaves the geometric split bounds unchanged. -/
theorem rechart_one_splitBound (C : Chart R P) (w : ToralPoint D ℚ) (d : ℚ)
    (X : Additive (lieKernel C.G Ω)) :
    (C.rechart 1).splitBound w d X ↔ C.splitBound w d X := by
  rw [C.rechart_bound, inv_one, map_one, Module.End.one_apply]

/-- Recharting by the unit point leaves the root vectors unchanged. -/
theorem rechart_root_one (C : Chart R P) (a : R) : (C.rechart 1).root a = C.root a := by
  simp [root, rechart]

/-- Recharting by the unit point leaves the torus points unchanged. -/
theorem rechart_point_one (C : Chart R P)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp Ω) :
    (C.rechart 1).point h = C.point h := by
  rw [rechart_point]; simp

/-- Moves into the recharting by a point equal to one are the carrying elements. -/
theorem carriesTo_of_eq_one {C : Chart R P} {m : GeometricLie.Points Ω C.G} (hm : m = 1)
    {v w : ToralPoint D ℚ} {n : rationalPoints C.G} : C.CarriesTo m v w n ↔ C.Carries v w n := by
  subst hm
  constructor
  · intro h
    refine ⟨fun χ => ?_, fun d X => ?_⟩
    · have := h.height χ
      simp at this
      exact_mod_cast this
    · rw [← C.rechart_one_splitBound]
      exact h.bounds d X
  · intro h
    refine ⟨fun χ => ?_, fun d X => ?_⟩
    · simp [h.height χ]
    · rw [C.rechart_one_splitBound]
      exact h.bounds d X

/-- Coordinates of a chart serve unchanged for its recharting by a point equal to one. -/
def Coordinates.rechartOfEq {C : Chart R P} (f : C.Coordinates) {m : GeometricLie.Points Ω C.G}
    (hm : m = 1) : (C.rechart m).Coordinates where
  coords := f.coords
  spec X := by
    subst hm
    rw [C.rechart_expand, map_one, Module.End.one_apply]
    exact f.spec X

/-- A chart realizing a transport still realizes it after recharting by a point equal
to one. -/
theorem Realizes.rechart_of_eq_one {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {m : GeometricLie.Points Ω C.G} (hm : m = 1) : (C.rechart m).Realizes t := by
  subst hm
  refine ⟨fun τ σ hσ h => ?_, fun τ σ hσ X => ?_, fun τ σ hσ a => ?_, fun σ hσ a => ?_⟩
  · obtain ⟨h', e, hχ⟩ := hC.torus τ σ hσ h
    exact ⟨h', by rw [rechart_point_one, rechart_point_one, e], hχ⟩
  · rw [rechart_expand, rechart_expand, map_one]
    exact hC.tangent τ σ hσ X
  · obtain ⟨c, hc, e⟩ := hC.multiplier τ σ hσ a
    exact ⟨c, hc, by rw [rechart_root_one, rechart_root_one, e]⟩
  · rw [rechart_root_one]
    exact hC.tame σ hσ a

/-- A chart restricts to itself along the identity. -/
theorem restricts_refl (C : Chart R P) : C.Restricts C (Set.Subset.refl R) (𝟙 C.G) :=
  Restricts.refl C

/-- The unit points of two charts are paired transporters. -/
theorem pairedTransporters_one {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
    {Q : TameGrading B'} (C : Chart R P) (E : Chart R Q) : C.PairedTransporters E 1 1 := by
  refine ⟨fun σ _ => smul_one σ, fun σ _ => smul_one σ,
    fun τ σ σ' _ _ => ⟨1, 1, [], fun _ => 1, fun _ => 1, ?_, ?_, by simp, fun χ => ?_⟩⟩
  · simp [point]
  · simp [point]
  · refine ⟨1, 1, ?_, ?_, SameGradedTerm.of_nonzero one_ne_zero (reduce_one_at_zero P)
      (reduce_one_at_zero Q)⟩
    · rw [Lie.characterValue, MonObj.one_comp, map_one]; rfl
    · rw [Lie.characterValue, MonObj.one_comp, map_one]; rfl

end Chart

end Langlands.Endoscopy.Weighted.Facet
