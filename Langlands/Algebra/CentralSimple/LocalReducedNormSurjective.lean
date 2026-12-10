import Langlands.Algebra.BrauerComparison.PeriodDegree
import Langlands.Algebra.CentralSimple.ReducedNormFiniteStage
import Langlands.Algebra.LocalDivisionUniformizer
import Langlands.Algebra.ReducedNormSubfield
import Langlands.ClassFieldTheory.Local.DivisionEmbeddingFromSplitting
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedDegree
import Langlands.ClassFieldTheory.Local.LocalDivisionBrauerOrder
import Langlands.GroupScheme.Quaternionic.MatrixReducedNorm

/-! # Reduced-norm surjectivity over a nonarchimedean local field -/

noncomputable section

open ValuativeRel Langlands.Brauer Langlands.CentralDivision
open Langlands.ClassFieldTheory.Local Langlands.LocalClassField Langlands.LocalField
open scoped TensorProduct

universe u

namespace Langlands.CentralSimple

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem division_reducedNormUnits_surjective (D : Type u) [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D] :
    Function.Surjective (reducedNormUnits K D K) := by
  intro a
  obtain ⟨L, hfin, _, hL, hdeg⟩ :=
    exists_finiteUnramified_finrank K (reducedDegree K D) (reducedDegree_pos K D)
  let := hfin
  let := FiniteExtension.normedField K L
  let := FiniteExtension.valuativeRel K L
  let := FiniteExtension.isLocalField K L
  let := spectralFiniteExtension_valuativeExtension K L
  let D₀ := divisionAlgebraCSA K D
  have hsplit : IsSplit (Brauer.baseChange L D₀) := by
    apply (classOf_eq_zero_iff _).mp
    rw [← scalarExtension_classOf]
    exact (scalarExtension_eq_zero_iff_degree_nsmul K L
      (spectralFiniteExtension_algebraMap_continuous K L) _).mpr (by
        rw [hdeg]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_classOf_dvd_reducedDegree D₀))
  let ι := embeddingOfSplitOfReducedDegree K D L hdeg hsplit
  let nrd := (reducedNormUnits K D K).comp
    (Units.map (Algebra.TensorProduct.includeRight : D →ₐ[K] K ⊗[K] D).toMonoidHom)
  let π := Units.mk0 (uniformizer K D) (uniformizer_ne_zero K D)
  have hπ : normalizedUnitOrder K (.ofMul (nrd π)) = 1 := ordD_uniformizer K D
  let m := normalizedUnitOrder K (.ofMul a)
  let b := a / nrd π ^ m
  have hb : normalizedUnitOrder K (.ofMul b) = 0 := by
    rw [ofMul_div, map_sub, ofMul_zpow, map_zsmul, hπ, zsmul_eq_mul, mul_one]
    exact sub_self m
  have hnorm : b ∈ normSubgroup K L :=
    (mem_normSubgroup_iff_of_localUnramified K L
      (spectralFiniteExtension_algebraMap_continuous K L)
      (localRamificationFactor_eq_one_of_arithmeticUnramified K L hL) b).mpr
      (hb.symm ▸ dvd_zero _)
  obtain ⟨t, ht⟩ := hnorm
  have hι : nrd (Units.map ι.toMonoidHom t) = b := by
    apply Units.ext
    exact (reducedNorm_eq_field_norm K D ι hdeg (t : L)).trans (congrArg Units.val ht)
  refine ⟨Units.map (Algebra.TensorProduct.includeRight : D →ₐ[K] K ⊗[K] D).toMonoidHom
    (Units.map ι.toMonoidHom t * π ^ m), ?_⟩
  change nrd (Units.map ι.toMonoidHom t * π ^ m) = a
  rw [map_mul, map_zpow, hι, div_mul_cancel]

/-- Every field unit is the reduced norm of a unit in any finite-dimensional
central simple algebra over a nonarchimedean local field. -/
theorem local_reducedNormUnits_surjective (A : CSA.{u, u} K) :
    Function.Surjective (reducedNormUnits K A K) := by
  classical
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  let := hn
  let : Algebra.IsCentral K D := isCentral_of_algEquiv_matrix e
  let i : Fin n := ⟨0, NeZero.pos n⟩
  have : Nonempty (Fin n) := ⟨i⟩
  intro a
  obtain ⟨v, hv⟩ := division_reducedNormUnits_surjective K D a
  let w := Function.update (fun _ : Fin n => (1 : K ⊗[K] D)) i (v : K ⊗[K] D)
  let M := (GroupScheme.FiniteAlgebraUnits.MatrixPoints.coefficientEquiv (m := Fin n) K D K).symm
    (Matrix.diagonal w)
  have hM : reducedNorm K (Matrix (Fin n) (Fin n) D) K M = (a : K) := by
    change GroupScheme.Quaternionic.matrixReducedNorm K (Matrix.diagonal w) = _
    rw [GroupScheme.Quaternionic.matrixReducedNorm_diagonal, Finset.prod_eq_single i]
    · simpa only [w, Function.update_self, reducedNormUnits_val] using congrArg Units.val hv
    · intro j _ hj
      simp [w, Function.update_of_ne hj]
    · simp
  let C := Langlands.Brauer.matrix (divisionAlgebraCSA K D) n
  let m := Algebra.TensorProduct.lid K C M
  let x : K ⊗[K] A := 1 ⊗ₜ[K] e.symm m
  have hx : reducedNorm K A K x = (a : K) :=
    (reducedNorm_one_tmul_algEquiv (A := C) (B := A) e.symm m).trans
      ((congrArg (reducedNorm K C K) ((Algebra.TensorProduct.lid K C).symm_apply_apply M)).trans hM)
  have hxunit := (isUnit_iff_reducedNorm_ne_zero A K x).mpr (hx ▸ a.ne_zero)
  exact ⟨hxunit.unit, Units.ext hx⟩

/-- A chosen reduced-norm lift at a nonarchimedean local field. -/
def localReducedNormLift (A : CSA.{u, u} K) (a : Kˣ) : (K ⊗[K] A)ˣ :=
  (local_reducedNormUnits_surjective K A a).choose

@[simp] theorem localReducedNormLift_spec (A : CSA.{u, u} K) (a : Kˣ) :
    reducedNormUnits K A K (localReducedNormLift K A a) = a :=
  (local_reducedNormUnits_surjective K A a).choose_spec

end Langlands.CentralSimple
