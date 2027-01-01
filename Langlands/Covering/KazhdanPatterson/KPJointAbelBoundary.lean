import Langlands.Covering.KazhdanPatterson.KPJointPlaceFlags

/-! # Two coordinate descriptions of the split weight and its scalar limit -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.TraceFormula Langlands.Global.RestrictionSplitCentre
open Langlands.QuotientIntegration NumberField
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits_val)
open scoped _root_.Topology
section Ring
variable {A : Type} [CommRing A]
local notation "W" => Langlands.GeneralLinear.permutation 2 A Fin.revPerm
local notation "δ" => diagonalMatrixUnits (n := Fin 2) A

/-- The lower unipotent in the second coordinate description. -/
def abelLowerShear (t : A) : Langlands.GeneralLinear 2 A where
  val := !![1,0;t,1]
  inv := !![1,0;-t,1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem abelLowerShear_zero : abelLowerShear (0 : A) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [abelLowerShear]

theorem continuous_abelLowerShear [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (abelLowerShear (A := A)) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [abelLowerShear, continuous_const, continuous_neg]
  exact continuous_id

/-- On the overlap the two matrices have bottom row `(d,x)` and determinant
`-1`. Their first rows differ by a multiple of the second. -/
theorem abelFlag_factor (d x : Aˣ) :
    δ ![d⁻¹,d] * (W * splitShear ((d⁻¹).val * x.val)) =
      δ ![-x⁻¹,x] * (splitShear (-((d⁻¹).val * x.val)) * abelLowerShear (d.val * (x⁻¹).val)) := by
  have he : (d⁻¹).val * x.val * (d.val * (x⁻¹).val) = 1 := by
    rw [mul_mul_mul_comm]; simp
  apply Units.ext
  ext i j
  simp only [Units.val_mul,diagonalMatrixUnits_val,Matrix.mul_apply,
    Fin.sum_univ_two,Langlands.GeneralLinear.permutation_entry]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.revPerm,Fin.rev,splitShear,abelLowerShear,he] <;>
    rw [mul_left_comm] <;> simp
end Ring

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "Y" => corootVector D α₀
local notation "e" => adelicHomeomorph F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
local notation "z₀" => placeCutoffCoordinate hi hK hρ α₀ Y
variable (v : Place F)
local notation "R" => placeCompletion F v
local notation "M" => Langlands.GeneralLinear 2 R
local notation "π₀" => adeleProjection F v
local notation "π₁" => Units.map (π₀).toMonoidHom
local notation "δ₀" => diagonalMatrixUnits (n := Fin 2) R
local notation "Z" => abelPlaceHeight F hK hρ v
local notation "W" => Langlands.GeneralLinear.permutation 2 (R) Fin.revPerm
local notation "m" => abelPlaceMatrix F v
local notation "ℓ" => abelPlaceLog F v

/-- The two flag heights in the chart where the relative difference is a unit. -/
def abelRegularWeight (d : (R)ˣ) (x : R) (g : M) : ℝ :=
  Z g + Z (W * (splitShear ((d⁻¹).val * x) * g)) - ℓ d

/-- The chart where the shear coordinate is a unit. Here the relative
difference can be zero. -/
def abelBoundaryWeight (d : R) (x : (R)ˣ) (g : M) : ℝ :=
  Z g + Z (abelLowerShear (d * (x⁻¹).val) * g) - ℓ x

local notation "U" => abelRegularWeight F hK hρ v
local notation "V" => abelBoundaryWeight F hK hρ v

theorem abelRegularWeight_eq (d : (R)ˣ) (x : R) (g : M) :
    U d x g = Z (splitShear ((d⁻¹).val * x) * g) +
      Z (δ₀ ![d⁻¹,d] * (W * (splitShear ((d⁻¹).val * x) * g))) := by
  rw [abelRegularWeight,abelPlaceHeight_shear,abelPlaceHeight_diagonal]
  change _ = Z g + ((ℓ d⁻¹ - ℓ d) / 2 + _)
  rw [abelPlaceLog_inv]
  ring

theorem abelRegularWeight_eq_boundary (d x : (R)ˣ) (g : M) : U d x.val g = V d.val x g := by
  rw [abelRegularWeight_eq,abelPlaceHeight_shear,← mul_assoc W,← mul_assoc,
    abelFlag_factor,mul_assoc,mul_assoc,abelPlaceHeight_diagonal,abelPlaceHeight_shear]
  change Z g + ((ℓ (-x⁻¹) - ℓ x) / 2 + _) = _
  rw [abelPlaceLog_neg,abelPlaceLog_inv,abelBoundaryWeight]
  ring

theorem abelBoundaryWeight_zero (x : (R)ˣ) (g : M) : V 0 x g = 2 * Z g - ℓ x := by
  rw [abelBoundaryWeight,zero_mul,abelLowerShear_zero,one_mul,two_mul]

theorem tendsto_abelRegularWeight {Idx : Type*} {l : Filter Idx} {d x : Idx → (R)ˣ} {g : Idx → M}
    {y : (R)ˣ} {a : M} (hd : Tendsto (fun i => (d i).val) l (𝓝 0))
    (hx : Tendsto x l (𝓝 y)) (hg : Tendsto g l (𝓝 a)) :
    Tendsto (fun i => U (d i) (x i).val (g i)) l (𝓝 (2 * Z a - ℓ y)) := by
  simp_rw [abelRegularWeight_eq_boundary,← abelBoundaryWeight_zero F hK hρ v y a]
  have hz := continuous_abelPlaceHeight F hK hρ v
  have hx' : Tendsto (fun i => ((x i)⁻¹).val) l (𝓝 (y⁻¹).val) :=
    (Units.continuous_val.tendsto _).comp hx.inv
  exact ((hz.continuousAt.tendsto.comp hg).add (hz.continuousAt.tendsto.comp
    (((continuous_abelLowerShear.tendsto _).comp (hd.mul hx')).mul hg))).sub
      ((continuous_abelPlaceLog F v).continuousAt.tendsto.comp hx)

/-- The local relative difference of an ordered regular rational pair. -/
def abelPlaceDifference (s : RegularSplitPair F) : (R)ˣ :=
  (π₁ (diagonalUnits F (splitShearScale F s)))⁻¹

variable (b : AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))
local notation "X" => Adeles F × (↥(jordanCompact F))

/-- In the local matrix the entire dependence on the diagonal pair enters
through its relative difference. -/
theorem placeAbelWeight_eq_regular (s : RegularSplitPair F) (p : X) :
    placeAbelWeight F hK hρ b s v p = U (abelPlaceDifference F v s) (π₀ p.1)
      (m (translatedBase F b p.2.val)) := by
  let r := diagonalUnits F (splitShearScale F s)
  have he : m (splitAbelBase F b s p) = splitShear (π₀ r.val * π₀ p.1) *
      m (translatedBase F b p.2.val) := by
    rw [splitAbelBase,translatedBase_mul,map_mul]
    change m ((e).symm (splitShear (r.val * p.1))) * _ = _
    rw [abelPlaceMatrix_shear,map_mul]
  have hd : m (splitShearCoroot F s) = δ₀ ![π₁ r,(π₁ r)⁻¹] := by
    rw [splitShearCoroot,abelPlaceMatrix_diagonal]
    congr 1
    funext i
    fin_cases i
    · rfl
    · change π₁ (diagonalUnits F (splitShearScale F s)⁻¹) = (π₁ r)⁻¹
      rw [map_inv,map_inv]
  rw [placeAbelWeight,← abelPlaceHeight_matrix,← abelPlaceHeight_matrix,map_mul,map_mul,
    he,hd,abelPlaceMatrix_swap,abelRegularWeight_eq,abelPlaceDifference,inv_inv]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
