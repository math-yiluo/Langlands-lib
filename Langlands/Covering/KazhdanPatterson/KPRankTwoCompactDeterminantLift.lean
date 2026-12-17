import Langlands.Covering.KazhdanPatterson.KPRankTwoCompactSections
import Langlands.Global.AdelicGLMaximalCompactConjugacy
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
  Langlands.Global.GeneralLinearGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.GeneralLinear.BlockShape

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin 2) 𝕜
local notation "B" => singletons 2
local notation "J" => GeneralLinearStandardFamily.blockIndex F 2 B
local notation "P" => StandardParabolicFamily.P (family F 2) J
local notation "M" => StandardParabolicFamily.M (family F 2) J
local notation "p" => StandardParabolicFamily.p (family F 2) J
local notation "l" => StandardParabolicFamily.l (family F 2) J
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := smoothStatement (Fin 2) 𝕜
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
set_option quotPrecheck false
local notation "W" => (Over.mk (𝟙 (Spec 𝕜)) ⟶ (G).X)
local notation "D" => AdelicGroupPoints F M
local notation "Pair" => Fin 2 → Ideles F
local notation "ι" => diagonalLevi F
local notation "H" => AdelicGroupPoints F G
open Langlands.Global.PrimitiveAdelicHeight
local notation "Q" => AdelicGroupPoints F P
local notation "toG" => map F P G p
local notation "det₀" => ordinaryDeterminant F
local notation "A₀" => adelicHomeomorph F 2
local notation "C₀" => standardCompactPoints F 2

/-- The continuous section of the determinant given by the first diagonal entry. -/
def determinantDiagonal : Ideles F →ₜ* Q where
  toFun a := map F M P l (ι (Pi.mulSingle 0 a))
  map_one' := by rw [Pi.mulSingle_one, map_one, map_one]
  map_mul' a b := by rw [Pi.mulSingle_mul, map_mul, map_mul]
  continuous_toFun := (map F M P l).continuous.comp
    ((continuous_diagonalLevi F).comp (continuous_mulSingle (A := fun _ : Fin 2 => Ideles F) 0))

local notation "d₀" => determinantDiagonal F

theorem determinantDiagonal_det (a : Ideles F) : det₀ (toG (d₀ a)) = a :=
  ordinaryDeterminant_diagonal F a

private theorem project_diagonal {R : Type} [CommRing R] (r : Adeles F →+* R) (g : H) :
    r.mapMatrix (A₀ (toG (d₀ (det₀ g)))).val =
      Matrix.diagonal (fun i => if i = 0 then (r.mapMatrix (A₀ g).val).det else 1) := by
  change r.mapMatrix (A₀ (toG (map F M P l (ι (Pi.mulSingle 0 (det₀ g)))))).val = _
  rw [diagonalLevi_matrix, ← RingHom.map_det]
  ext i j
  change r (Matrix.diagonal _ i j) = _
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl, Pi.mulSingle_eq_same]
      rfl
    · rw [ite_eq_right hi, Pi.mulSingle_eq_of_ne hi, Units.val_one, map_one]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

private theorem project_unitary {R : Type} [CommRing R] [StarRing R]
    (r : Adeles F →+* R) (g : H) (h : r.mapMatrix (A₀ g).val ∈ Matrix.unitaryGroup (Fin 2) R) :
    r.mapMatrix (A₀ (toG (d₀ (det₀ g)))).val ∈ Matrix.unitaryGroup (Fin 2) R := by
  rw [project_diagonal]
  apply Matrix.diagonal_mem_unitary.mpr
  apply Pi.mem_unitary_iff.mpr
  intro i
  split
  · exact Matrix.det_of_mem_unitary h
  · exact (unitary R).one_mem

private theorem project_integral (g : H) (v : FinitePlace F)
    (h : ∀ i j, finiteProjection F v ((A₀ g).val i j) ∈ v.adicCompletionIntegers F) (i j : Fin 2) :
    finiteProjection F v ((A₀ (toG (d₀ (det₀ g)))).val i j) ∈ v.adicCompletionIntegers F := by
  let O := (v.adicCompletionIntegers F).toSubring
  change (finiteProjection F v).mapMatrix (A₀ (toG (d₀ (det₀ g)))).val i j ∈ O
  rw [project_diagonal, Matrix.diagonal_apply]
  split_ifs
  · exact det_mem_of_forall_mem O h
  · exact O.one_mem
  · exact O.zero_mem

/-- Taking the determinant and putting it in the first diagonal entry
preserves the standard compact subgroup. -/
theorem determinantDiagonal_mem {g : H} (hg : g ∈ C₀) : toG (d₀ (det₀ g)) ∈ C₀ := by
  change A₀ g ∈ standardCompact F 2 at hg
  change A₀ _ ∈ standardCompact F 2
  rw [mem_standardCompact_iff, mem_standardInfiniteCompact_iff, FiniteAdelicGL.mem_standardIntegral]
    at hg ⊢
  let r : Adeles F →+* NumberField.mixedEmbedding.mixedSpace F :=
    (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp (RingHom.fst _ _)
  refine ⟨⟨fun v => project_unitary F ((realCoord v).comp r) g (hg.1.1 v),
    fun v => project_unitary F ((complexCoord v).comp r) g (hg.1.2 v)⟩, ?_, ?_⟩
  · exact fun i j v => project_integral F g v (fun i j => hg.2.1 i j v) i j
  · simp only [← map_inv] at hg ⊢
    exact fun i j v => project_integral F g⁻¹ v (fun i j => hg.2.2 i j v) i j

/-- Every maximal compact of adelic GL₂ admits a parabolic lift of its
determinant, with conjugator supplied by maximal compact conjugacy. -/
theorem exists_compactDeterminantLift {K : Subgroup H} (hK : IsMaximalCompactSubgroup F G K) :
    Nonempty (CompactDeterminantLift p K (det₀).toMonoidHom) := by
  obtain ⟨b,hb⟩ := adelicGLMaximalCompactConjugacy F 2 K hK
  refine ⟨⟨b, fun t => d₀ (det₀ t.val),
    (d₀).continuous.comp ((det₀).continuous.comp continuous_subtype_val),
    by simp only [Subgroup.coe_one, map_one], fun t => ?_,
    fun t => determinantDiagonal_det F _⟩⟩
  have ht : b * t.val * b⁻¹ ∈ C₀ := by rw [← hb]; exact ⟨_, t.property, rfl⟩
  have hd := determinantDiagonal_mem F ht
  rw [map_mul (det₀), map_mul (det₀), map_inv (det₀), mul_comm (det₀ b), mul_assoc, mul_inv_cancel, mul_one, ← hb] at hd
  obtain ⟨k,hk,he⟩ := hd
  change b * k * b⁻¹ = _ at he
  rw [← he]
  simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  exact hk

end Langlands.KazhdanPatterson.RankTwoMoments
