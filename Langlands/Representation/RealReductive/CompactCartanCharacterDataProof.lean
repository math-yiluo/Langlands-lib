import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.CompactCartanCharacterDataStatement
import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.ProductExpChart
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Proof of the compact Cartan character data -/

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

private theorem exp_mem_compactCartan (h𝔱 : R.IsCompactCartan 𝔱) {X : R.lieAlgebra}
    (hX : X ∈ 𝔱) : R.exp X ∈ R.compactCartanSubgroup 𝔱 := by
  refine R.mem_compactCartanSubgroup.mpr ⟨R.exp_mem_connectedComponentOfOne X, ?_⟩
  intro Y hY
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  rw [R.coe_toUnits_exp]
  exact (R.commute_of_mem_cartan h𝔱.1 hX hY).exp_left

private theorem mem_of_exp_smul_mem_compactCartan (h𝔱 : R.IsCompactCartan 𝔱)
    {X : R.lieAlgebra} (hX : ∀ s : ℝ, R.exp (s • X) ∈ R.compactCartanSubgroup 𝔱) :
    X ∈ 𝔱 := by
  rw [← h𝔱.1.self_normalizing]
  apply (𝔱.mem_normalizer_iff X).mpr
  intro Y hY
  have hfix (s : ℝ) : R.adjoint (R.exp (s • X)) Y = Y :=
    (R.mem_compactCartanSubgroup.mp (hX s)).2 Y hY
  have hd := R.hasDerivAt_adjoint_exp_smul_apply X Y 0
  rw [hfix 0, (funext hfix : (fun s : ℝ => R.adjoint (R.exp (s • X)) Y) = fun _ => Y)] at hd
  rw [hd.unique (hasDerivAt_const (0 : ℝ) Y)]
  exact 𝔱.zero_mem

private theorem normalizer_preserves_cartan (h𝔱 : R.IsCompactCartan 𝔱)
    {n : G} (hn : n ∈ weylNormalizer (Subgroup.connectedComponentOfOne G)
      (R.compactCartanSubgroup 𝔱)) {X : R.lieAlgebra} (hX : X ∈ 𝔱) :
    R.adjoint n X ∈ 𝔱 := by
  apply mem_of_exp_smul_mem_compactCartan R 𝔱 h𝔱
  intro s
  rw [← map_smul, R.exp_adjoint_eq]
  exact (Subgroup.mem_normalizer_iff.mp hn.2 _).mp
    (exp_mem_compactCartan R 𝔱 h𝔱 (𝔱.smul_mem s hX))

private theorem finite_roots : Set.Finite {α : 𝔱 →ₗ[ℝ] ℂ | R.IsRoot 𝔱 α} := by
  classical
  let b := Module.finBasis ℝ 𝔱
  let A (i : Fin (Module.finrank ℝ 𝔱)) :=
    LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (b i : R.lieAlgebra))
  let S (i : Fin (Module.finrank ℝ 𝔱)) := {z : ℂ | (A i).charpoly.IsRoot z}
  let (i : Fin (Module.finrank ℝ 𝔱)) : Finite (S i) :=
    Set.finite_coe_iff.mpr (Polynomial.finite_setOfPred_isRoot (A i).charpoly_monic.ne_zero)
  let f (α : {α : 𝔱 →ₗ[ℝ] ℂ | R.IsRoot 𝔱 α}) (i : Fin (Module.finrank ℝ 𝔱)) : S i := by
    refine ⟨α.val (b i), ?_⟩
    change (A i).charpoly.IsRoot (α.val (b i))
    obtain ⟨Y, hY, hnY⟩ := Submodule.exists_mem_ne_zero_of_ne_bot α.property.2
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mp
    apply Module.End.hasEigenvalue_of_hasEigenvector
    exact ⟨Module.End.mem_eigenspace_iff.mpr ((R.mem_rootSpace 𝔱).mp hY (b i)), hnY⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro α β h
  apply Subtype.ext
  exact b.ext fun i => congrArg Subtype.val (congrFun h i)

namespace RealReductiveGroup

/-- Every form on a Cartan subalgebra has a coroot vector for the negative trace form. -/
theorem exists_corootVector_of_isCartanSubalgebra (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (α : 𝔱 →ₗ[ℝ] ℂ) :
    ∃ H, R.IsCorootVector 𝔱 α H := by
  let B : 𝔱 →ₗ[ℝ] Module.Dual ℝ 𝔱 :=
    -(R.lieAlgebraTraceForm.comp 𝔱.incl.toLinearMap 𝔱.incl.toLinearMap)
  have hB (X Y : 𝔱) : B X Y = -R.lieAlgebraTraceForm X Y := rfl
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro X hX
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply R.eq_zero_of_cartanTraceForm_eq_zero h𝔱 X.property
    intro Y hY
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hX) (⟨Y, hY⟩ : 𝔱)
    rw [hB, LinearMap.zero_apply, neg_eq_zero] at h
    exact h
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨H, hH⟩ := hsurj (Complex.imLm.comp α)
  refine ⟨H, fun X => ?_⟩
  have h := LinearMap.congr_fun hH X
  rw [hB, R.lieAlgebraTraceForm_apply] at h
  exact h

/-- Symmetry of the trace form lets the root pairing be computed on the vector of the parameter. -/
theorem rootPairing_eq_im_apply_corootVector (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (lam α : 𝔱 →ₗ[ℝ] ℂ) :
    R.rootPairing 𝔱 lam α = (α (R.corootVector 𝔱 lam)).im := by
  have hlam := R.isCorootVector_corootVector 𝔱
    (R.exists_corootVector_of_isCartanSubalgebra 𝔱 h𝔱 lam)
  have hα := R.isCorootVector_corootVector 𝔱
    (R.exists_corootVector_of_isCartanSubalgebra 𝔱 h𝔱 α)
  unfold rootPairing
  rw [← hlam (R.corootVector 𝔱 α), ← hα (R.corootVector 𝔱 lam), traceForm_comm]

end RealReductiveGroup

private theorem positive_system_of_regular_parameter (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : R.IsRegularParameter 𝔱 lam) :
    R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam) := by
  let X := R.corootVector 𝔱 lam
  have hpair := R.rootPairing_eq_im_apply_corootVector 𝔱 h𝔱 lam
  refine ⟨X, ?_, ?_⟩
  · intro α hα he
    exact hlam α hα (by rw [hpair, he, Complex.zero_im])
  · ext α
    change (R.IsRoot 𝔱 α ∧ 0 < R.rootPairing 𝔱 lam α) ↔
      (R.IsRoot 𝔱 α ∧ 0 < (α X).im)
    rw [hpair]

/-- Exponentiation, the normalizer action, and the root and character data of a compact Cartan. -/
theorem compactCartanCharacterData : CompactCartanCharacterDataStatement R := by
  intro 𝔱 h𝔱
  refine ⟨fun X => exp_mem_compactCartan R 𝔱 h𝔱 X.property,
    fun n hn X hX => normalizer_preserves_cartan R 𝔱 h𝔱 hn hX, finite_roots R 𝔱,
    fun _ h => positive_system_of_regular_parameter R 𝔱 h𝔱.1 h, ?_⟩
  intro lam Θ hΘ
  obtain ⟨ξ, _, _, hξ, hdiff, _, _⟩ := hΘ
  let N := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  have h₁ : ∀ X ∈ 𝔱.toSubmodule, R.adjoint ((1 : N) : G) X ∈ 𝔱.toSubmodule := by
    intro X hX
    simpa only [Subgroup.coe_one, map_one, LinearEquiv.coe_one, id_eq] using hX
  have h₁' : ∀ X ∈ 𝔱, R.adjoint ((1 : N) : G)⁻¹ X ∈ 𝔱 := by
    intro X hX
    simpa only [Subgroup.coe_one, inv_one, map_one, LinearEquiv.coe_one, id_eq] using hX
  have hw : R.weylAct 𝔱 ((1 : N) : G) h₁' lam = lam := by
    ext X
    rw [R.weylAct_apply]
    congr 1
    exact Subtype.ext (by simp)
  refine ⟨ξ (QuotientGroup.mk (1 : N)), hξ _, ?_⟩
  simpa only [hw] using (hdiff (1 : N) h₁ h₁').1

end Langlands.RealReductive
