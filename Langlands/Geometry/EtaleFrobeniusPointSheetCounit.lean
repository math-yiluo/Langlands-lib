import Langlands.Geometry.EtaleFrobeniusPointSheetEvaluation
import WeilConjectures.TraceFormula.LefschetzVerdier

/-! # The proper counit description of point-sheet evaluation -/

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
local notation "R[" f "]" => boundedConstructibleLowerStar ℓ f
local notation "I[" f "]" => boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f
local notation "A[" f "]" => boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ f
local notation "B[" f "]" => boundedConstructibleUpperStarLowerStarAdjunction ℓ f

set_option maxHeartbeats 800000 in
private theorem properUnit_comp_comparison {Y : SeparatedFiniteType Ω}
    (b : RationalPoint Y.base) [IsProper b.left]
    (p : Y.base ⟶ point Ω) [IsProper p.left]
    (g : point Ω ⟶ point Ω) [IsProper g.left] (w : b ≫ p = g)
    (K : Realized ℓ Y.base.left) :
    (L[p]).map ((A[b]).unit.app K) ≫
        (boundedConstructibleLowerShriekCompOfEq ℓ w).inv.app ((U[b]).obj K) ≫
        (I[g]).hom.app ((U[b]).obj K) =
      (I[p]).hom.app K ≫ (B[g]).unit.app ((R[p]).obj K) ≫
        (R[g]).map ((boundedConstructibleUpperStarCompOfEq ℓ w).hom.app ((R[p]).obj K) ≫
          (U[b]).map ((B[p]).counit.app K)) := by
  subst g
  let S := boundedConstructibleLowerShriekComp_padicAlgCl ℓ b p
  let T := boundedConstructibleLowerStarComp ℓ b p
  let M := (U[b]).obj K
  have h : S.inv.app M ≫ (I[b ≫ p]).hom.app M =
      (I[p]).hom.app ((L[b]).obj M) ≫ (R[p]).map ((I[b]).hom.app M) ≫ T.hom.app M := by
    have he := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp ℓ b p M
    rw [← cancel_epi (S.hom.app M), Iso.hom_inv_id_app_assoc]
    rw [reassoc_of% he, Iso.inv_hom_id_app, Category.comp_id]
  change (L[p]).map ((B[b]).unit.app K ≫ (I[b]).inv.app M) ≫
    (S.inv.app M ≫ 𝟙 _) ≫ (I[b ≫ p]).hom.app M = _
  rw [Category.comp_id, h, (I[p]).hom.naturality_assoc, ← (R[p]).map_comp_assoc,
    Category.assoc, Iso.inv_hom_id_app]
  have he : (B[b]).unit.app K ≫ 𝟙 ((R[b]).obj M) = (B[b]).unit.app K :=
    Category.comp_id _
  rw [he]
  change (I[p]).hom.app K ≫ (R[p]).map ((B[b]).unit.app K) ≫ T.hom.app M =
    (I[p]).hom.app K ≫ (B[b ≫ p]).unit.app ((R[p]).obj K) ≫ (R[b ≫ p]).map
      ((𝟙 _ ≫ (boundedConstructibleUpperStarComp Λ ℓ b p).hom.app ((R[p]).obj K)) ≫
        (U[b]).map ((B[p]).counit.app K))
  rw [Category.id_comp]
  exact congrArg ((I[p]).hom.app K ≫ ·)
    (map_unit_comp_conjugateIsoEquiv_inv_app (B[p]) (B[b]) (B[b ≫ p])
      (boundedConstructibleUpperStarComp Λ ℓ b p) K)

private theorem comparison_comp_identity {M N D E : Realized ℓ (point Ω).left}
    (a : D ⟶ E) (s : E ⟶ (L[𝟙 (point Ω)]).obj M) (d : D ⟶ N)
    (c : (U[𝟙 (point Ω)]).obj N ⟶ M)
    (h : a ≫ s ≫ (I[𝟙 (point Ω)]).hom.app M =
      d ≫ (B[𝟙 (point Ω)]).unit.app N ≫ (R[𝟙 (point Ω)]).map c) :
    a ≫ s ≫ (boundedConstructibleLowerShriekId ℓ (point Ω)).hom.app M =
      d ≫ (boundedConstructibleUpperStarId Λ ℓ (point Ω)).inv.app N ≫ c := by
  rw [boundedConstructibleLowerShriekId, Iso.trans_hom, NatTrans.comp_app,
    reassoc_of% h, boundedConstructibleLowerStarId, unit_map_comp_conjugateIsoEquiv_hom_app]

/-- Evaluation along a proper section is the pullback of the proper counit. -/
def PointSheetCounitStatement {Y : SeparatedFiniteType Ω} (b : RationalPoint Y.base)
    [IsProper b.left] (p : Y.base ⟶ point Ω) [IsProper p.left]
    (w : b ≫ p = 𝟙 (point Ω)) (K : Realized ℓ Y.base.left) : Prop :=
    (L[p]).map ((A[b]).unit.app K) ≫
        (boundedConstructibleLowerShriekCompOfEq ℓ w).inv.app ((U[b]).obj K) ≫
        (boundedConstructibleLowerShriekId ℓ (point Ω)).hom.app ((U[b]).obj K) =
      (I[p]).hom.app K ≫ (boundedConstructibleUpperStarId Λ ℓ (point Ω)).inv.app ((R[p]).obj K) ≫
        (boundedConstructibleUpperStarCompOfEq ℓ w).hom.app ((R[p]).obj K) ≫
        (U[b]).map ((B[p]).counit.app K)

set_option maxHeartbeats 900000 in
theorem properUnit_comp_id {Y : SeparatedFiniteType Ω} (b : RationalPoint Y.base)
    [IsProper b.left] (p : Y.base ⟶ point Ω) [IsProper p.left]
    (w : b ≫ p = 𝟙 (point Ω)) (K : Realized ℓ Y.base.left) :
    (L[p]).map ((A[b]).unit.app K) ≫
        (boundedConstructibleLowerShriekCompOfEq ℓ w).inv.app ((U[b]).obj K) ≫
        (boundedConstructibleLowerShriekId ℓ (point Ω)).hom.app ((U[b]).obj K) =
      (I[p]).hom.app K ≫ (boundedConstructibleUpperStarId Λ ℓ (point Ω)).inv.app ((R[p]).obj K) ≫
        (boundedConstructibleUpperStarCompOfEq ℓ w).hom.app ((R[p]).obj K) ≫
        (U[b]).map ((B[p]).counit.app K) := by
  apply comparison_comp_identity
  exact properUnit_comp_comparison b p (𝟙 (point Ω)) w K

set_option maxHeartbeats 900000 in
theorem pointSheetEvaluation_eq_counit {Y : SeparatedFiniteType Ω} (b : RationalPoint Y.base)
    [IsProper b.left] [IsProper (toPoint Y.base).left] (K : Realized ℓ Y.base.left) :
    pointSheetEvaluation (ℓ := ℓ) (Y := Y) b K =
      (I[toPoint Y.base]).hom.app K ≫
        (boundedConstructibleUpperStarId Λ ℓ (point Ω)).inv.app ((R[toPoint Y.base]).obj K) ≫
        (boundedConstructibleUpperStarCompOfEq ℓ (toPoint_ext (b ≫ toPoint Y.base)
          (𝟙 (point Ω)))).hom.app ((R[toPoint Y.base]).obj K) ≫
        (U[b]).map ((B[toPoint Y.base]).counit.app K) := by
  have h := properUnit_comp_id (ℓ := ℓ) (Y := Y) b (toPoint Y.base)
    (toPoint_ext (b ≫ toPoint Y.base) (𝟙 (point Ω))) K
  rw [pointSheetEvaluation, h]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
