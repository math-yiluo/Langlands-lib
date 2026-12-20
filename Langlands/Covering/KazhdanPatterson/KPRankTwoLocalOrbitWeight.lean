import Langlands.Covering.KazhdanPatterson.KPRankTwoPlaceIntegral
import Langlands.Covering.KazhdanPatterson.KPJointAdelicOrbit
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula Langlands.QuotientIntegration
  JacquetLanglands
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Langlands.BaseChange (baseChange)
open private singletonAt eval_singletonAt from Langlands.Covering.KazhdanPatterson.KPTraceAdelicSplit
open private finiteComparison from Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "P" => RegularSplitPair F
local notation "V" => KTheory.NumberFieldPlace F
local notation "A" => AdelicGL F 2
local notation "L" => fun v : V => Langlands.GeneralLinear 2 (KTheory.placeCompletion F v)
local notation "E" => kpAdelicGLEval (K := F) 2
local notation "B" => fun v : V => baseChange F (KTheory.placeCompletion F v) 2
local notation "e" => adelicHomeomorph F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "δ₀" => diagonalMatrixUnits (n := Fin 2) F
local notation "R₀" => kpTraceNormOneEmbedding F 2
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "D" => kpTraceNormSplit (K := F) (r := 2) (by decide)

/-- The matrix evaluation and the local group scheme point detect the same component. -/
theorem atPlace_eq_of_kpAdelicGLEval_eq (v : V) {a b : A} (h : E v a = E v b) :
    atPlace F G v.swap ((e).symm a) = atPlace F G v.swap ((e).symm b) := by
  have hmap (g : A) : Matrix.GeneralLinearGroup.map (adeleProjection F v.swap).toRingHom g =
      localGLHomeomorph F 2 v.swap (atPlace F G v.swap ((e).symm g)) := by
    conv_lhs => rw [← (e).apply_symm_apply g]
    exact (GroupScheme.GeneralLinear.affinePointsEquiv_naturality (n := Fin 2) (R := 𝕜)
      (CommAlgCat.ofHom (adeleProjection F v.swap)) ((e).symm g)).symm
  apply (localGLHomeomorph F 2 v.swap).injective
  rw [← hmap, ← hmap]
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun g : (L) v => g.val i j) h
  cases v with
  | inl v => exact (finiteComparison (K := F) v).symm.injective hij
  | inr v => exact hij

private theorem diagonal_of_commute (s : P) (a : A)
    (ha : Commute (AdelicGL.rational F 2 (δ₀ s.val)) a) : a ∈ (δ).range := by
  rw [mem_range_diagonalMatrixUnits_iff]
  intro i j hij
  have he : ((AdelicGL.rational F 2 (δ₀ s.val)).val * a.val) i j =
      (a.val * (AdelicGL.rational F 2 (δ₀ s.val)).val) i j :=
    congrArg (fun g : A => g.val i j) ha.eq
  rw [rational_diagonalMatrixUnits, diagonalMatrixUnits_val, Matrix.diagonal_mul,
    Matrix.mul_diagonal, mul_comm (a.val i j)] at he
  have hne : (s.val i : F) - (s.val j : F) ≠ 0 :=
    sub_ne_zero.mpr fun h' => hij (s.property (Units.ext h'))
  have hu := (isUnit_iff_ne_zero.mpr hne).map (algebraMap F (Adeles F))
  rw [map_sub] at hu
  apply hu.mul_left_cancel
  rw [mul_zero, sub_mul]
  exact sub_eq_zero.mpr he

private theorem singleton_diagonal (s : P) (v : V) (a : C ((B) v (δ₀ s.val))) :
    singletonAt 2 v a.val ∈ (δ).range := by
  apply diagonal_of_commute F s
  have ha := a.property
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, inv_mul_eq_iff_eq_mul] at ha
  apply kpAdelicGL_ext
  intro j
  rw [map_mul, map_mul, eval_singletonAt]
  by_cases h : j = v
  · subst j
    rw [Pi.mulSingle_eq_same, kpAdelicGLEval_rational]
    exact ha
  · rw [Pi.mulSingle_eq_of_ne h, mul_one, one_mul]

private theorem splitScalar_diagonal (s : P) (t : ℝ≥0ˣ) : (D) (t, 1) ∈ (δ).range := by
  apply diagonal_of_commute F s
  change Commute (R₀ (δ₀ s.val)).val ((D) (t, 1))
  rw [← kpTraceNormSplit_one (by decide : 2 ≠ 0) (R₀ (δ₀ s.val))]
  apply Commute.map
  exact show (1, R₀ (δ₀ s.val)) * (t, 1) = (t, 1) * (1, R₀ (δ₀ s.val)) by simp


attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
  (hmax : IsMaximalCompactSubgroup F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) K)
local notation "w" => placeSplitWeight F hK hρ

/-- Evaluate the translated weight on a conjugator in the full adelic group. -/
def matrixOrbitWeight (b : H) (v : V) (g : A) : ℝ :=
  w v.swap ((e).symm g * (normOneTranslation F b).val)

local notation "m" => matrixOrbitWeight F hK hρ

theorem continuous_matrixOrbitWeight (b : H) (v : V) : Continuous (m b v) :=
  (continuous_placeSplitWeight F hK hρ v.swap).comp ((e).symm.continuous.mul continuous_const)

theorem matrixOrbitWeight_congr (b : H) (v : V) {a g : A} (h : E v a = E v g) :
    m b v a = m b v g := by
  apply placeSplitWeight_congr
  rw [map_mul, map_mul, atPlace_eq_of_kpAdelicGLEval_eq F v h]

include hmax in
theorem matrixOrbitWeight_diagonal (b : H) (v : V) {a : A} (ha : a ∈ (δ).range) (g : A) :
    m b v (a * g) = m b v g := by
  obtain ⟨u,rfl⟩ := ha
  rw [matrixOrbitWeight, map_mul, mul_assoc, placeSplitWeight_diagonal F hK hρ hmax]
  rfl

/-- The translated weight as a function on the local centralizer quotient. -/
def localOrbitWeight (b : H) (v : V) (s : P) : LeftQuotient (C ((B) v (δ₀ s.val))) → ℝ :=
  LeftCosetSpace.lift _ (fun g => m b v (singletonAt 2 v g)) (by
    intro a g
    rw [map_mul, matrixOrbitWeight_diagonal F hK hρ hmax b v (singleton_diagonal F s v a)])

/-- Weight on the same quotient as the ordinary and projected cover orbital functions. -/
def linearOrbitWeight (b : H) (v : V) (s : P) : LeftQuotient (C (R₀ (δ₀ s.val))) → ℝ :=
  LeftCosetSpace.lift _ (fun g => m b v g.val) (by
    intro a g
    have ha : a.val ∈ ordinaryDiagonal F := (centralizer_rationalDiagonal F s.val s.property).le a.property
    exact matrixOrbitWeight_diagonal F hK hρ hmax b v (a := a.val.val) ha g.val)

local notation "l" => localOrbitWeight F hK hρ hmax
local notation "W" => linearOrbitWeight F hK hρ hmax

theorem continuous_localOrbitWeight (b : H) (v : V) (s : P) : Continuous (l b v s) :=
  (LeftCosetSpace.continuous_iff _).mpr
    ((continuous_matrixOrbitWeight F hK hρ b v).comp (singletonAt 2 v).continuous)

theorem continuous_linearOrbitWeight (b : H) (v : V) (s : P) : Continuous (W b v s) :=
  (LeftCosetSpace.continuous_iff _).mpr
    ((continuous_matrixOrbitWeight F hK hρ b v).comp continuous_subtype_val)

theorem linearOrbitWeight_mk (b : H) (v : V) (s : P) (g : N) :
    W b v s (Quotient.mk _ g) = placeSplitOrbitWeight F hK hρ hmax b v.swap
      (leftQuotientMap (ordinaryDiagonal F) g) := rfl

/-- Evaluation on the norm-one part uses only the original local component. -/
theorem linearOrbitWeight_normSplit (b : H) (v : V) (s : P) (g : A) :
    W b v s (Quotient.mk _ ((D).symm g).2) = l b v s (Quotient.mk _ (E v g)) := by
  change m b v ((D).symm g).2.val = m b v (singletonAt 2 v (E v g))
  refine Eq.trans (b := m b v g) ?_ (matrixOrbitWeight_congr F hK hρ b v ?_)
  · obtain ⟨⟨t,x⟩,rfl⟩ := (D).surjective g
    rw [(D).symm_apply_apply]
    have he : (D) (t,x) = (D) (t,1) * x.val := by
      rw [← kpTraceNormSplit_one (by decide : 2 ≠ 0) x, ← map_mul]
      simp
    rw [he, matrixOrbitWeight_diagonal F hK hρ hmax b v (splitScalar_diagonal F s t)]
  · rw [eval_singletonAt, Pi.mulSingle_eq_same]

end Langlands.KazhdanPatterson.RankTwoMoments
