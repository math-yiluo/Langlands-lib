import Langlands.Algebra.MatrixPositiveLog
import Langlands.Algebra.PositiveInvolutionMatrix
import Langlands.Group.PositivePowerPolynomial
import Langlands.Representation.RealReductive.CartanDecomposition
import Mathlib.LinearAlgebra.Lagrange

/-! # The logarithm of the positive factor in the Cartan decomposition -/

noncomputable section

open Filter NormedSpace
open scoped ContDiff MatrixOrder Matrix.Norms.L2Operator Topology

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura Langlands.MatrixPositiveLog
open Langlands.Group.PositivePowerPolynomial

/-- Polynomial functions remain polynomial after restriction along a linear map
from a finite real coordinate space. -/
private theorem exists_coordinate_polynomial {A ι : Type*} [AddCommGroup A] [Module ℝ A]
    [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] A)
    {f : A → ℝ} (hf : f ∈ polynomialFunctions A) :
    ∃ q : MvPolynomial ι ℝ, ∀ x, MvPolynomial.eval x q = f (L x) := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ℓ, rfl⟩ := hf
    let b := Pi.basisFun ℝ ι
    refine ⟨∑ i, MvPolynomial.C (ℓ (L (b i))) * MvPolynomial.X i, fun x => ?_⟩
    have h := congrArg (ℓ.comp L) (b.sum_repr x)
    simpa [b, smul_eq_mul, mul_comm] using h
  | algebraMap c =>
    exact ⟨MvPolynomial.C c, fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨q, hq⟩ := hf
    obtain ⟨r, hr⟩ := hg
    exact ⟨q + r, fun x => by simp [hq, hr]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨q, hq⟩ := hf
    obtain ⟨r, hr⟩ := hg
    exact ⟨q * r, fun x => by simp [hq, hr]⟩

namespace RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "ι" => Fin (Module.finrank ℝ A)
local notation "Mat" => Matrix ι ι ℝ
local notation "ρ" => AlgebraInvolution.regularMatrix R.dagger_isPositive
local notation "L" => LinearMap.leftInverse (AlgHom.toLinearMap ρ)

private theorem regLeftInverse (a : A) : L (ρ a) = a :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (AlgebraInvolution.regularMatrix_injective R.dagger_isPositive)) a

private theorem regularMatrix_exp (a : A) : ρ (NormedSpace.exp a) = NormedSpace.exp (ρ a) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact map_exp ρ (ρ).toLinearMap.continuous_of_finiteDimensional a

/-- The matrix of \(a^\dagger a\) in the faithful regular representation. -/
private def gramMatrix (a : A) : Mat :=
  ρ (R.dagger a * a)

private theorem gramMatrix_pos (a : Aˣ) : IsStrictlyPositive (R.gramMatrix a) := by
  have hu : IsUnit (R.gramMatrix a) := (R.dagger.units a * a).isUnit.map ρ
  apply hu.isStrictlyPositive
  rw [gramMatrix, map_mul, AlgebraInvolution.regularMatrix_apply_involution]
  exact star_mul_self_nonneg _

private theorem exists_log_preimage (a : Aˣ) :
    ∃ z, ρ z = CFC.log (R.gramMatrix a) := by
  classical
  let M := R.gramMatrix a
  let s := (Matrix.finite_real_spectrum (A := M)).toFinset
  let q := Lagrange.interpolate s id Real.log
  refine ⟨Polynomial.aeval (R.dagger (a : A) * (a : A)) q, ?_⟩
  calc
    _ = Polynomial.aeval M q :=
      (Polynomial.aeval_algHom_apply ρ (R.dagger (a : A) * (a : A)) q).symm
    _ = cfc q.eval M := (cfc_polynomial q M (R.gramMatrix_pos a).isSelfAdjoint).symm
    _ = CFC.log M := by
      apply cfc_congr
      intro x hx
      exact Lagrange.eval_interpolate_at_node Real.log Function.injective_id.injOn
        ((Set.Finite.mem_toFinset _).mpr hx)

/-- The logarithm of \(g^\dagger g\) in the ambient real algebra. -/
def logGram (g : G) : A := L (CFC.log (R.gramMatrix (R.toUnits g)))

private theorem map_logGram (g : G) :
    ρ (R.logGram g) = CFC.log (R.gramMatrix (R.toUnits g)) := by
  obtain ⟨z, hz⟩ := R.exists_log_preimage (R.toUnits g)
  rw [logGram, ← hz, R.regLeftInverse]

theorem dagger_logGram (g : G) : R.dagger (R.logGram g) = R.logGram g := by
  apply AlgebraInvolution.regularMatrix_injective R.dagger_isPositive
  rw [AlgebraInvolution.regularMatrix_apply_involution, R.map_logGram]
  exact IsSelfAdjoint.log.star_eq

theorem exp_logGram (g : G) :
    NormedSpace.exp (R.logGram g) = R.dagger (R.toUnits g : A) * (R.toUnits g : A) := by
  apply AlgebraInvolution.regularMatrix_injective R.dagger_isPositive
  rw [R.regularMatrix_exp, R.map_logGram]
  exact CFC.exp_log _ (R.gramMatrix_pos (R.toUnits g))

theorem logGram_eq_of_exp (g : G) {x : A} (hσ : R.dagger x = x)
    (hx : NormedSpace.exp x = R.dagger (R.toUnits g : A) * (R.toUnits g : A)) :
    R.logGram g = x := by
  have hm : R.gramMatrix (R.toUnits g) = ρ (NormedSpace.exp x) := (congrArg (⇑ρ) hx).symm
  have hs : IsSelfAdjoint (ρ x) := by
    change star (ρ x) = ρ x
    rw [← AlgebraInvolution.regularMatrix_apply_involution, hσ]
  apply AlgebraInvolution.regularMatrix_injective R.dagger_isPositive
  rw [R.map_logGram, hm, R.regularMatrix_exp, CFC.log_exp _ hs]

private theorem expUnit_logGram_mem_hull (g : G) (t : ℝ) :
    expUnit A (t • R.logGram g) ∈ R.hull := by
  let a := R.toUnits g
  let M := R.gramMatrix a
  let hM : IsStrictlyPositive M := R.gramMatrix_pos a
  let h := hM.isSelfAdjoint.isHermitian
  let D := conjDiagonal h.eigenvectorUnitary
  let Z := R.logGram g
  let u := R.dagger.units a * a
  have hu : u ∈ R.hull :=
    R.hull.mul_mem (R.dagger_mem_hull a (R.toUnits_mem_hull g)) (R.toUnits_mem_hull g)
  have hcurve (r : ℝ) :
      L (D (powerPoint h.eigenvalues r)) = NormedSpace.exp (r • Z) := by
    change L (D (fun i => h.eigenvalues i ^ r)) = NormedSpace.exp (r • Z)
    rw [← exp_smul_log_eq_conjDiagonal hM, ← R.map_logGram g, ← map_smul ρ,
      ← R.regularMatrix_exp, R.regLeftInverse]
  have hnat (n : ℕ) : expUnit A ((n : ℝ) • Z) = u ^ n := by
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    apply Units.ext
    rw [coe_expUnit, Nat.cast_smul_eq_nsmul, exp_nsmul, Units.val_pow_eq_pow_val, R.exp_logGram]
    rfl
  refine (R.mem_hull _).mpr fun p hp => ?_
  obtain ⟨q, hq⟩ := exists_coordinate_polynomial ((L).comp D.toLinearMap) (R.equations_le hp)
  have hpol (r : ℝ) :
      MvPolynomial.eval (powerPoint h.eigenvalues r) q = p (expUnit A (r • Z) : A) := by
    rw [hq]
    change p (L (D (powerPoint h.eigenvalues r))) = p (NormedSpace.exp (r • Z))
    rw [hcurve]
  rw [← hpol t]
  refine eval_powerPoint_eq_zero q h.eigenvalues (fun i => (eigenvalues_pos hM i).le) ?_ t
  intro n
  rw [hpol, hnat n]
  exact (R.mem_hull _).mp (R.hull.pow_mem hu n) p hp

/-- The logarithm of \(g^\dagger g\) belongs to the Lie algebra of \(G\). -/
theorem logGram_mem_lieAlgebra (g : G) : R.logGram g ∈ R.lieAlgebra := by
  let c : ℝ → R.hull := fun t => ⟨expUnit A (t • R.logGram g), R.expUnit_logGram_mem_hull g t⟩
  have hc : Continuous c :=
    ((continuous_expUnit A).comp (continuous_id.smul continuous_const)).subtype_mk _
  let H : Subgroup R.hull := R.toUnits.range.subgroupOf R.hull
  have hclopen : IsClopen (H : Set R.hull) :=
    ⟨H.isClosed_of_isOpen R.isOpen_range, R.isOpen_range⟩
  have h0 : (0 : ℝ) ∈ c ⁻¹' (H : Set R.hull) := by
    change expUnit A ((0 : ℝ) • R.logGram g) ∈ R.toUnits.range
    have he : expUnit A (0 : A) = 1 := Units.ext (by simp)
    rw [zero_smul, he]
    exact R.toUnits.range.one_mem
  have hall := (hclopen.preimage hc).eq_univ ⟨0, h0⟩
  refine (R.mem_lieAlgebra).mpr fun t => ?_
  have ht : t ∈ c ⁻¹' (H : Set R.hull) := hall.symm ▸ Set.mem_univ t
  change expUnit A (t • R.logGram g) ∈ R.toUnits.range at ht
  obtain ⟨g', hg'⟩ := ht
  exact ⟨g', congrArg Units.val hg'⟩

/-- The ambient logarithm of \(g^\dagger g\) has a smooth local extension in the
ambient algebra at the value of \(g\). -/
theorem exists_logGram_extension (g : G) :
    ∃ f : A → A, ContDiffAt ℝ ∞ f (R.toUnits g : A) ∧
      ∀ᶠ h in 𝓝 g, f (R.toUnits h : A) = R.logGram h := by
  have hgram : ContDiff ℝ ∞ R.gramMatrix := by
    have hρ := (ρ).toLinearMap.toContinuousLinearMap.contDiff (n := ∞)
    have hσ := R.dagger.linear.toContinuousLinearMap.contDiff (n := ∞)
    exact hρ.comp (hσ.mul contDiff_id)
  obtain ⟨f, hf, he⟩ := exists_log_extension (R.gramMatrix_pos (R.toUnits g))
  have hc : Continuous (fun h => R.gramMatrix (R.toUnits h : A)) :=
    hgram.continuous.comp (Units.continuous_val.comp R.isEmbedding.continuous)
  refine ⟨fun a => L (f (R.gramMatrix a)), ?_, ?_⟩
  · exact (L).toContinuousLinearMap.contDiff.contDiffAt.comp _
      (hf.comp _ hgram.contDiffAt)
  · filter_upwards [(hc.tendsto g).eventually he] with h hh
    exact congrArg L (hh (R.gramMatrix_pos (R.toUnits h)))

end RealReductiveGroup
end Langlands.RealReductive
