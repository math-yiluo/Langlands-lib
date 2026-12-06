import Langlands.Global.GeneralLinearResidualBlockSwapIntegral
import Langlands.Global.RankinSelberg.DualExpansionRectMeasure

/-! # Matrix coordinates for the adelic block-swap integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (twoBlockWeight)
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {a b n : ℕ}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance : Smooth (GLG).X.hom := smoothStatement (Fin n) (CommRingCat.of F)

private local instance (r s : ℕ) : MeasurableSpace (Matrix (Fin r) (Fin s) (Adeles F)) := borel _

private local instance (r s : ℕ) : BorelSpace (Matrix (Fin r) (Fin s) (Adeles F)) := ⟨rfl⟩

/-- The parameter-twisted section evaluated at the target block unipotent in matrix
coordinates, preceded by the inverse of the block permutation. -/
def blockSwapMatrixIntegrand (hab : a + b = n)
    {P : GroupScheme (Spec (CommRingCat.of F))} {p : P ⟶ GLG}
    [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hK : IsIwasawaCompact p K) (hba : b + a = n)
    (φ : AdelicGroupPoints F GLG → ℂ) (lam : ComplexCharacterParameter F P)
    (g : AdelicGroupPoints F GLG) (X : Matrix (Fin b) (Fin a) (Adeles F)) : ℂ :=
  let v := (GeneralLinearBlockUnipotent.adelicCoordinates F hba).symm (Multiplicative.ofAdd X)
  hK.parameterTwist φ lam
    ((innerAdelicPoint F GLG (blockSwapPoint (F := F) hab))⁻¹ * v.val * g)

set_option maxHeartbeats 600000 in
private theorem integral_normalizedHaar_eq_rectangle (h : a + b = n)
    (V : SubgroupFunctor GLG)
    [IsClosed (AdelicSubgroupPoints.adelicPoints F GLG V : Set (AdelicGroupPoints F GLG))]
    (hV : V = GeneralLinearBlockUnipotent.subgroup F h) (f : AdelicGroupPoints F GLG → ℂ) :
    (∫ v : AdelicSubgroupPoints.adelicPoints F GLG V,
      f v.val ∂AdelicSubgroupPoints.normalizedHaarMeasure F GLG V) =
      ∫ X, f (((GeneralLinearBlockUnipotent.adelicCoordinates F h).symm
        (Multiplicative.ofAdd X)).val) ∂rectangleMeasure F a b := by
  subst V
  subst n
  let e := (RankinSelbergGlobal.Unfolding.rectHomeomorph F a b).toMeasurableEquiv
  let haar := GeneralLinearBlockUnipotent.normalizedBlockHaarMeasure F (rfl : a + b = a + b)
  calc
    _ = ∫ v, f ((e.symm (e v)).val) ∂haar := by
      simp [haar, GeneralLinearBlockUnipotent.normalizedBlockHaarMeasure]
    _ = ∫ X, f (e.symm X).val ∂Measure.map e haar := by
      symm
      exact integral_map_equiv e (fun X => f (e.symm X).val)
    _ = _ := by
      rw [RankinSelbergGlobal.Unfolding.rectangleMeasure_eq_map' F a b]
      rfl

set_option maxHeartbeats 800000 in
/-- The block-swap intertwining integral over all target matrices, with the Haar
measure assigning covolume one to the entrywise principal matrices. -/
theorem intertwiningIntegral_blockSwap_matrix (hab : a + b = n)
    {P U V : GroupScheme (Spec (CommRingCat.of F))}
    {p : P ⟶ GLG} (iU : U ⟶ P) (j : V ⟶ GLG)
    [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
    [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hK : IsIwasawaCompact p K) (hba : b + a = n)
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hab))
    (hV : SubgroupFunctor.range j =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hba))
    (φ : AdelicGroupPoints F GLG → ℂ) (lam : ComplexCharacterParameter F P)
    (g : AdelicGroupPoints F GLG) :
    hK.intertwiningIntegral iU j (blockSwapPoint (F := F) hab) φ lam g =
      ∫ X, blockSwapMatrixIntegrand hab hK hba φ lam g X ∂rectangleMeasure F b a := by
  rw [intertwiningIntegral_blockSwap hab iU j hK hba hU hV]
  let : IsClosed (AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range j) :
      Set (AdelicGroupPoints F GLG)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F GLG j
  exact integral_normalizedHaar_eq_rectangle hba (SubgroupFunctor.range j) hV
    (fun v => hK.parameterTwist φ lam
      ((innerAdelicPoint F GLG (blockSwapPoint (F := F) hab))⁻¹ * v * g))

end Langlands.Global.GeneralLinearResidual
