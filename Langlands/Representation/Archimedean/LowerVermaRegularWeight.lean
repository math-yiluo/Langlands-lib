import Langlands.Representation.Archimedean.LowerVermaShiftedCharacter
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight

/-! # Regular shifted weights for lower Verma central characters -/

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Archimedean.VermaShifted

open VermaGL SpecialLinearWeights

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (A : glU n →ₐ[ℂ] Module.End ℂ V)

local notation "F" => fun i j => A (unitU n i j)

/-- A lower weight vector is killed by the strictly lower matrix units and is
an eigenvector for each diagonal matrix unit. -/
def IsLowerWeightVector (v : V) (lam : Fin n → ℂ) : Prop :=
  (∀ i j : Fin n, j < i → F i j v = 0) ∧ (∀ i : Fin n, F i i v = lam i • v)

private theorem matrixUnit_comm (i j p q : Fin n) :
    F i j * F p q - F p q * F i j =
      (if j = p then F i q else 0) - (if q = i then F p j else 0) := by
  have h := congrArg A (VermaCentral.unitU_comm n i j p q)
  simpa only [map_sub, map_mul, apply_ite, map_zero] using h

private abbrev grading : Module.End ℂ V := ∑ i : Fin n, (i.val : ℂ) • F i i

private theorem grading_comm (i j : Fin n) :
    grading A * F i j - F i j * grading A =
      ((i.val : ℂ) - (j.val : ℂ)) • F i j := by
  calc
    _ = ∑ p : Fin n, (p.val : ℂ) • (F p p * F i j - F i j * F p p) := by
      simp only [grading, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        smul_sub, Finset.sum_sub_distrib]
    _ = _ := by
      simp_rw [matrixUnit_comm A]
      simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, sub_smul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A nonzero finite-dimensional subspace stable under the lower triangular
operators contains a nonzero lower weight vector. -/
theorem exists_isLowerWeightVector (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (hS : S ≠ ⊥) (hstable : ∀ i j : Fin n, j ≤ i → ∀ v ∈ S, F i j v ∈ S) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ lam, IsLowerWeightVector A v lam := by
  classical
  let D := grading A
  have hD (v : V) (hv : v ∈ S) : D v ∈ S := by
    simp only [D, grading, LinearMap.sum_apply, LinearMap.smul_apply]
    exact S.sum_mem fun i _ => S.smul_mem _ (hstable i i le_rfl v hv)
  let D' := D.restrict hD
  let T (i : Fin n) := (F i i).restrict (hstable i i le_rfl)
  have hT (i j : Fin n) : Commute (T i) (T j) := by
    change T i * T j = T j * T i
    ext v
    have h := matrixUnit_comm A i i j j
    by_cases hij : i = j
    · subst j
      rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), sub_self, sub_eq_zero] at h
      exact LinearMap.congr_fun h v.val
  have hDT (i : Fin n) : Commute D' (T i) := by
    change D' * T i = T i * D'
    ext v
    have h := grading_comm A i i
    rw [sub_self, zero_smul, sub_eq_zero] at h
    exact LinearMap.congr_fun h v.val
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue D'
  have hfin := Module.End.finite_hasEigenvalue D'
  obtain ⟨μ, hμ, hmax⟩ := hfin.toFinset.exists_max_image Complex.re
    ⟨μ₀, hfin.mem_toFinset.mpr hμ₀⟩
  rw [Set.Finite.mem_toFinset] at hμ
  have hstab (i : Fin n) (w : S) (hw : w ∈ Module.End.eigenspace D' μ) :
      T i w ∈ Module.End.eigenspace D' μ := by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [← Module.End.mul_apply, (hDT i).eq, Module.End.mul_apply, hw, map_smul]
  obtain ⟨v, hv, hv0, hw⟩ := exists_common_eigenvector T hT Finset.univ
    (Module.End.eigenspace D' μ) hμ (fun i _ w => hstab i w)
  choose lam hlam using fun i => hw i (Finset.mem_univ i)
  have hvD : D v.val = μ • v.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
  refine ⟨v.val, v.property, fun h => hv0 (Subtype.ext h), lam, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    let w : S := ⟨F i j v.val, hstable i j hij.le v.val v.property⟩
    have hshift := eigen_shift (grading_comm A i j) hvD
    have hwD : D' w = (μ + ((i.val : ℂ) - (j.val : ℂ))) • w := Subtype.ext hshift
    have hw0 : w ≠ 0 := fun h => hne (congrArg Subtype.val h)
    have hev := Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hwD, hw0⟩)
    have hle := hmax _ (hfin.mem_toFinset.mpr hev)
    have hij' : (j.val : ℝ) < i.val := by exact_mod_cast hij
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hle
    linarith
  · intro i
    exact congrArg Subtype.val (hlam i)

private theorem exists_nat_sub_lowerWeight [FiniteDimensional ℂ V]
    {v : V} (hv : v ≠ 0) {lam : Fin n → ℂ} (hlam : IsLowerWeightVector A v lam)
    {i j : Fin n} (hij : i < j) : ∃ k : ℕ, lam j - lam i = k := by
  let H := F j j - F i i
  let X := F j i
  let Y := F i j
  have hxy : X * Y - Y * X = H := by
    simpa [H, X, Y] using matrixUnit_comm A j i i j
  have hHX : H * X - X * H = 2 • X := by
    calc
      _ = (F j j * X - X * F j j) - (F i i * X - X * F i i) := by
        dsimp [H]
        noncomm_ring
      _ = _ := by
        dsimp [X]
        rw [matrixUnit_comm A j j j i, matrixUnit_comm A i i j i]
        simp only [hij.ne, ite_false, ite_true, sub_zero, zero_sub, sub_neg_eq_add,
          two_nsmul]
  have hHY : H * Y - Y * H = -(2 • Y) := by
    calc
      _ = (F j j * Y - Y * F j j) - (F i i * Y - Y * F i i) := by
        dsimp [H]
        noncomm_ring
      _ = _ := by
        dsimp [Y]
        rw [matrixUnit_comm A j j i j, matrixUnit_comm A i i i j]
        simp only [hij.ne.symm, ite_false, ite_true, sub_zero, zero_sub, two_nsmul, neg_add_rev]
        abel
  have hHv : H v = (lam j - lam i) • v := by
    rw [LinearMap.sub_apply, hlam.2 j, hlam.2 i, sub_smul]
  exact (GLReynolds.sl2_nat hxy hHX hHY hv hHv (hlam.1 j i hij)).1

/-- The real parts of the shifted lower weight of a finite-dimensional module
are strictly increasing. -/
theorem strictMono_re_shifted_lowerWeight [FiniteDimensional ℂ V]
    {v : V} (hv : v ≠ 0) {lam : Fin n → ℂ} (hlam : IsLowerWeightVector A v lam) :
    StrictMono (fun i => (lam i).re + (i.val : ℝ)) := by
  intro i j hij
  obtain ⟨k, hk⟩ := exists_nat_sub_lowerWeight A hv hlam hij
  have hre := congrArg Complex.re hk
  have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
  simp only [Complex.sub_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- A lower weight with the infinitesimal character of a nonzero
finite-dimensional module has pairwise distinct shifted real parts. -/
theorem injective_re_shifted_of_same_centralAction {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (B : glU n →ₐ[ℂ] Module.End ℂ W)
    (hcentral : ∀ z : center n, ∃ d : ℂ, A z = d • 1 ∧ B z = d • 1)
    {v : V} (hv : v ≠ 0) {lam : Fin n → ℂ} (hlam : IsLowerWeightVector A v lam) :
    Function.Injective (fun i => (lam i).re + (i.val : ℝ)) := by
  obtain ⟨w, _, hw, μ, hμ⟩ :=
    exists_isLowerWeightVector B ⊤ top_ne_bot (fun _ _ _ _ _ => Submodule.mem_top)
  have hchars : character n lam = character n μ := by
    ext z
    obtain ⟨d, hA, hB⟩ := hcentral z
    have hx := character_action n lam A v hlam.1 hlam.2 z
    have hy := character_action n μ B w hμ.1 hμ.2 z
    rw [hA, LinearMap.smul_apply, Module.End.one_apply, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at hx
    rw [hB, LinearMap.smul_apply, Module.End.one_apply, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at hy
    exact (sub_eq_zero.mp (hx.resolve_right hv)).symm.trans (sub_eq_zero.mp (hy.resolve_right hw))
  obtain ⟨σ, hσ⟩ := (character_eq_iff lam μ).mp hchars
  have hre (i : Fin n) : (lam i).re + (i.val : ℝ) = (μ (σ i)).re + ((σ i).val : ℝ) := by
    simpa only [Complex.add_re, Complex.natCast_re] using congrArg Complex.re (hσ i)
  intro i j h
  apply σ.injective
  apply (strictMono_re_shifted_lowerWeight B hw hμ).injective
  exact (hre i).symm.trans (h.trans (hre j))

end Langlands.Archimedean.VermaShifted
