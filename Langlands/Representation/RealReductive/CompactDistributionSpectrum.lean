import Langlands.Representation.RealReductive.CompactDistributionDerivative
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.DirectSum.Module

/-! # Real compact Casimir decomposition of finite distributions -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory
open scoped InnerProductSpace ComplexConjugate DirectSum

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

local notation "D₀" => R.smoothTestFunctions
local notation "T" => Module.End ℂ R.smoothTestFunctions
local notation "E" => R.kFiniteDistributionAlgebra.toSubmodule
local notation "C" => B.compactCasimirTestAction
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
private local instance : AddCommGroup T := inferInstance
private local instance : AddCommGroup E := Submodule.addCommGroup E

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
  [μ.IsMulRightInvariant]

local notation "j" => R.smoothTestToL2 μ

/-- Right multiplication by the compact Casimir on the distribution algebra. -/
def compactDistributionAction : Module.End ℂ E where
  toFun a := ⟨(a : T) * C, R.mem_distribution_of_mem_rightOperatorOrbitSpan a.2
    (B.mul_compactCasimirTestAction_mem_rightOperatorOrbitSpan μ a
      (R.mem_rightOperatorOrbitSpan a))⟩
  map_add' a b := Subtype.ext (add_mul (a : T) b C)
  map_smul' z a := Subtype.ext (smul_mul_assoc z (a : T) C)

local notation "L" => B.compactDistributionAction μ

/-- The subspace with given real right compact Casimir eigenvalue. -/
def compactDistributionEigenspace (lam : ℝ) : Submodule ℂ E :=
  (L).eigenspace (lam : ℂ)

theorem mem_compactDistributionEigenspace {lam : ℝ} {a : E} :
    a ∈ B.compactDistributionEigenspace μ lam ↔ (a : T) * C = (lam : ℂ) • (a : T) := by
  rw [compactDistributionEigenspace, Module.End.mem_eigenspace_iff, ← Subtype.val_inj]
  rfl

theorem compactDistributionEigenspace_iSupIndep :
    iSupIndep (B.compactDistributionEigenspace μ) :=
  (L).eigenspaces_iSupIndep.comp Complex.ofReal_injective

local notation "d" => fun (b : E) (p : D₀) => distributionDualTest μ b (R.conjugateSmoothTest p)

omit [μ.Regular] in
private theorem exists_detecting_test {a : E} (ha : a ≠ 0) :
    ∃ p : D₀, j ((d) a p) ≠ 0 := by
  by_contra! h
  apply ha
  apply Subtype.ext
  apply R.operatorTestPairing_injective μ
  change R.operatorTestPairing μ a = R.operatorTestPairing μ 0
  rw [map_zero]
  funext p f
  rw [R.operatorTestPairing_eq_dual]
  change ⟪j ((d) a p), j f⟫_ℂ = 0
  rw [h p, inner_zero_left]

private theorem pairing_action (a : E) (p f : D₀) :
    ⟪j ((d) (L a) p), j f⟫_ℂ = ⟪j ((d) a p), j (C f)⟫_ℂ := by
  rw [← R.operatorTestPairing_eq_dual, ← R.operatorTestPairing_eq_dual]
  rfl

private theorem real_of_eigen {a : E} {z : ℂ} (ha : a ≠ 0) (he : L a = z • a) :
    (z.re : ℂ) = z := by
  obtain ⟨p, hp⟩ := exists_detecting_test μ ha
  let u := (d) a p
  have h : ⟪j u, j (C u)⟫_ℂ = z * ⟪j u, j u⟫_ℂ := by
    rw [← B.pairing_action μ a p u, he, ← R.operatorTestPairing_eq_dual,
      ← R.operatorTestPairing_eq_dual μ a p u]
    change R.operatorTestPairing μ (z • (a : T)) p u = _
    rw [map_smul]
    rfl
  apply Complex.conj_eq_iff_re.mp
  apply mul_right_cancel₀ (show ⟪j u, j u⟫_ℂ ≠ 0 from mt inner_self_eq_zero.mp hp)
  have hconj := congrArg (starRingEnd ℂ) h
  rw [map_mul, inner_conj_symm, inner_conj_symm, B.inner_compactCasimirTestAction, h] at hconj
  exact hconj.symm

private theorem no_chain (a : E) (z : ℂ) (he : L (L a - z • a) = z • (L a - z • a)) :
    L a = z • a := by
  by_contra h
  let b := L a - z • a
  have hb : b ≠ 0 := sub_ne_zero.mpr h
  have hz := B.real_of_eigen μ hb he
  obtain ⟨p, hp⟩ := exists_detecting_test μ hb
  let u := (d) b p
  have hu : C u = z • u := by
    have hb' : (b : T) * C = (z.re : ℂ) • (b : T) := by
      rw [hz]
      exact congrArg Subtype.val (show L b = z • b from he)
    exact (B.compactCasimirTestAction_distributionDualTest μ b hb' (R.conjugateSmoothTest p)).trans
      (by rw [hz])
  apply hp
  rw [← inner_self_eq_zero (𝕜 := ℂ), ← R.operatorTestPairing_eq_dual]
  change R.operatorTestPairing μ ((L a : T) - z • (a : T)) p u = 0
  rw [map_sub, map_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    R.operatorTestPairing_eq_dual, B.pairing_action, R.operatorTestPairing_eq_dual,
    hu, map_smul, inner_smul_right, smul_eq_mul, sub_self]

private theorem eigen_of_power (z : ℂ) (n : ℕ) (a : E)
    (ha : ((L - z • (1 : Module.End ℂ E)) ^ n) a = 0) : L a = z • a := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at ha
    rw [ha, map_zero, smul_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply] at ha
    exact B.no_chain μ a z (ih _ ha)

/-- The compact Casimir has pure real point spectrum on the distribution algebra
in the algebraic sense. Each element is a finite sum of eigenvectors. -/
theorem iSup_compactDistributionEigenspace_eq_top :
    (⨆ lam, B.compactDistributionEigenspace μ lam) = ⊤ := by
  let S := ⨆ lam, B.compactDistributionEigenspace μ lam
  have hS (z : ℂ) : (L).maxGenEigenspace z ≤ S := by
    intro b hb
    by_cases h : b = 0
    · exact h.symm ▸ S.zero_mem
    obtain ⟨n, hn⟩ := ((L).mem_maxGenEigenspace z b).mp hb
    have he := B.eigen_of_power μ z n b hn
    apply Submodule.mem_iSup_of_mem z.re
    rw [compactDistributionEigenspace, Module.End.mem_eigenspace_iff, B.real_of_eigen μ h he]
    exact he
  refine top_unique fun a _ => ?_
  let V := R.rightOperatorOrbitSpan (a : T)
  let W := V.comap (E).subtype
  let i : W →ₗ[ℂ] V := ((E).subtype.comp W.subtype).codRestrict V fun b => b.property
  let : FiniteDimensional ℂ V := Module.Finite.iff_fg.mpr
    (R.hasFiniteOperatorOrbits_of_mem a.2).right
  let : FiniteDimensional ℂ W := FiniteDimensional.of_injective i (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : V => x.val) h)))
  have hW : ∀ b, b ∈ W → L b ∈ W := fun b hb =>
    B.mul_compactCasimirTestAction_mem_rightOperatorOrbitSpan μ a (b := b) hb
  have ht : (⊤ : Submodule ℂ W) ≤ S.comap W.subtype := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top ((L).restrict hW)]
    refine iSup_le fun z => ?_
    rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict]
    exact Submodule.comap_mono (hS z)
  exact ht (show (⟨a, R.mem_rightOperatorOrbitSpan a⟩ : W) ∈ (⊤ : Submodule ℂ W) from Submodule.mem_top)

/-- Summing the compact Casimir components is a linear equivalence. -/
def compactDistributionSumEquiv : (⨁ lam : ℝ, B.compactDistributionEigenspace μ lam) ≃ₗ[ℂ] E := by
  classical
  refine LinearEquiv.ofBijective (DirectSum.coeLinearMap _) ⟨?_, ?_⟩
  · exact (B.compactDistributionEigenspace_iSupIndep μ).dfinsupp_lsum_injective
  · rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap]
    exact B.iSup_compactDistributionEigenspace_eq_top μ

theorem compactDistributionSumEquiv_lof (lam : ℝ) (a : B.compactDistributionEigenspace μ lam) :
    B.compactDistributionSumEquiv μ
      (DirectSum.lof ℂ ℝ (fun t => ↥(B.compactDistributionEigenspace μ t)) lam a) = a.val := by
  classical
  exact DirectSum.coeLinearMap_of _ _ _

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
