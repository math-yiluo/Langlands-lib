import Langlands.Geometry.EtaleFrobeniusOpenRestrictionTrace
import WeilConjectures.TraceFormula.LocalTerm

/-! # Evaluation on an open and closed point sheet -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "L[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "A[" f "]" => boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ f

/-- Evaluate the compactly supported direct image along a point section. -/
def pointSheetEvaluation {Y : SeparatedFiniteType Ω} (b : RationalPoint Y.base)
    [IsProper b.left] (K : Realized ℓ Y.base.left) :
    (L[toPoint Y.base]).obj K ⟶ (U[b]).obj K :=
  (L[toPoint Y.base]).map ((A[b]).unit.app K) ≫
    (boundedConstructibleLowerShriekCompOfEq ℓ (toPoint_ext (b ≫ toPoint Y.base)
      (𝟙 (point Ω)))).inv.app ((U[b]).obj K) ≫
    (boundedConstructibleLowerShriekId ℓ (point Ω)).hom.app ((U[b]).obj K)

private theorem counit_comp_unit_of_counit {D E : Type*} [Category D] [Category E]
    {L : D ⥤ E} {U : E ⥤ D} (o : L ⊣ U) (p : U ⊣ L)
    (K : E) [Epi (o.unit.app (U.obj K))]
    (h : o.unit.app (U.obj K) ≫ p.counit.app (U.obj K) = 𝟙 (U.obj K)) :
    o.counit.app K ≫ p.unit.app K = 𝟙 (L.obj (U.obj K)) := by
  have hε : U.map (o.counit.app K) = p.counit.app (U.obj K) := by
    rw [← cancel_epi (o.unit.app (U.obj K)), o.right_triangle_components, h]
  calc
    _ = p.unit.app (L.obj (U.obj K)) ≫ L.map (U.map (o.counit.app K)) :=
      (p.unit_naturality (o.counit.app K)).symm
    _ = _ := by
      rw [hε]
      exact p.right_triangle_components (U.obj K)

set_option maxHeartbeats 600000 in
private theorem openTraceCounit_comp_properUnit {Y : SeparatedFiniteType Ω}
    (b : RationalPoint Y.base) [IsOpenImmersion b.left] [IsProper b.left]
    (K : Realized ℓ Y.base.left) :
    openTraceCounit b K ≫ (A[b]).unit.app K = 𝟙 _ := by
  let o := boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ b
  let P := boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ b
  let I := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ b
  let a := o.ofNatIsoLeft P.symm
  have ho : IsIso (a.unit.app ((U[b]).obj K)) := by
    change IsIso (o.unit.app ((U[b]).obj K) ≫ (U[b]).map (P.inv.app ((U[b]).obj K)))
    infer_instance
  have hε : openTraceCounit b K = a.counit.app K := by
    rw [openTraceCounit, counit_app_ofNatIsoRight_upperShriekIsoUpperStar]
    rfl
  rw [hε]
  apply counit_comp_unit_of_counit a (A[b]) K
  have h := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_clopen ℓ b ((U[b]).obj K)
  change o.unit.app ((U[b]).obj K) ≫ (U[b]).map
      (P.inv.app ((U[b]).obj K) ≫ I.hom.app ((U[b]).obj K)) ≫
      (boundedConstructibleUpperStarLowerStarAdjunction ℓ b).counit.app ((U[b]).obj K) = _ at h
  change (o.unit.app ((U[b]).obj K) ≫ (U[b]).map (P.inv.app ((U[b]).obj K))) ≫
      ((U[b]).map (I.hom.app ((U[b]).obj K)) ≫
        (boundedConstructibleUpperStarLowerStarAdjunction ℓ b).counit.app ((U[b]).obj K)) = _
  simpa only [Functor.map_comp, Category.assoc] using h

set_option maxHeartbeats 550000 in
private theorem openTraceCounit_comp_properUnit_eq_zero {Y : SeparatedFiniteType Ω}
    (b c : RationalPoint Y.base) [IsOpenImmersion b.left] [IsProper c.left]
    (h : Disjoint (Set.range b.left.base) (Set.range c.left.base)) (K : Realized ℓ Y.base.left) :
    openTraceCounit b K ≫ (A[c]).unit.app K = 0 := by
  have hz : (U[c]).map (openTraceCounit b K) = 0 :=
    (isZero_boundedConstructibleUpperStar_obj_lowerShriek b c h ((U[b]).obj K)).eq_of_src _ _
  rw [← (A[c]).unit_naturality, hz, Functor.map_zero, comp_zero]

/-- Evaluation retracts the inclusion of an open point sheet into compactly supported sections. -/
def PointSheetInclusionSplitStatement {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] {Y : SeparatedFiniteType Ω}
    (b : RationalPoint Y.base) [IsOpenImmersion b.left] [IsProper b.left]
    (K : Realized ℓ Y.base.left) : Prop :=
  pointSheetInclusion b K ≫ pointSheetEvaluation b K = 𝟙 _

set_option maxHeartbeats 550000 in
/-- Evaluation on the included point sheet is the identity. -/
theorem pointSheetInclusion_comp_evaluation {Y : SeparatedFiniteType Ω}
    (b : RationalPoint Y.base) [IsOpenImmersion b.left] [IsProper b.left]
    (K : Realized ℓ Y.base.left) :
    PointSheetInclusionSplitStatement b K := by
  let e := boundedConstructibleLowerShriekCompOfEq ℓ
    (toPoint_ext (b ≫ toPoint Y.base) (𝟙 (point Ω)))
  let i := boundedConstructibleLowerShriekId ℓ (point Ω)
  change (i.inv.app ((U[b]).obj K) ≫ e.hom.app ((U[b]).obj K) ≫
      (L[toPoint Y.base]).map (openTraceCounit b K)) ≫
      ((L[toPoint Y.base]).map ((A[b]).unit.app K) ≫ e.inv.app ((U[b]).obj K) ≫
        i.hom.app ((U[b]).obj K)) = _
  simp only [Category.assoc, ← Functor.map_comp_assoc, openTraceCounit_comp_properUnit]
  rw [(L[toPoint Y.base]).map_id, Category.id_comp, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  rfl

set_option maxHeartbeats 550000 in
/-- Evaluation on a point with disjoint image vanishes on the included sheet. -/
theorem pointSheetInclusion_comp_evaluation_eq_zero {Y : SeparatedFiniteType Ω}
    (b c : RationalPoint Y.base) [IsOpenImmersion b.left] [IsProper c.left]
    (h : Disjoint (Set.range b.left.base) (Set.range c.left.base))
    (K : Realized ℓ Y.base.left) :
    pointSheetInclusion b K ≫ pointSheetEvaluation c K = 0 := by
  let eb := boundedConstructibleLowerShriekCompOfEq ℓ
    (toPoint_ext (b ≫ toPoint Y.base) (𝟙 (point Ω)))
  let ec := boundedConstructibleLowerShriekCompOfEq ℓ
    (toPoint_ext (c ≫ toPoint Y.base) (𝟙 (point Ω)))
  let i := boundedConstructibleLowerShriekId ℓ (point Ω)
  change (i.inv.app ((U[b]).obj K) ≫ eb.hom.app ((U[b]).obj K) ≫
      (L[toPoint Y.base]).map (openTraceCounit b K)) ≫
      ((L[toPoint Y.base]).map ((A[c]).unit.app K) ≫ ec.inv.app ((U[c]).obj K) ≫
        i.hom.app ((U[c]).obj K)) = 0
  simp only [Category.assoc, ← Functor.map_comp_assoc,
    openTraceCounit_comp_properUnit_eq_zero b c h, Functor.map_zero, zero_comp, comp_zero]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
