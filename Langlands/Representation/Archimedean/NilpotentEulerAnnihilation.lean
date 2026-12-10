import Langlands.Representation.Archimedean.NilpotentEulerChart
import Langlands.HarmonicAnalysis.Distribution.EulerDistributionAction
import Langlands.HarmonicAnalysis.Distribution.NormalEulerAnnihilation

/-!
# Local Euler annihilation on a nilpotent rank stratum

An infinitesimally invariant distribution supported in a bounded nilpotent
rank set satisfies a local Euler polynomial at points of the top rank.
-/

noncomputable section

open Filter Module Polynomial Set Topology TopologicalSpace
open scoped Manifold ContDiff Distributions
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "Distr" => 𝓓'((⊤ : Opens E), ℂ)
local notation "Euler" =>
  LinearMap.restrictScalars ℝ (eulerDistributionAction (Ω := (⊤ : Opens E)))

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- Infinitesimally adjoint-invariant distributions form the common kernel
of the linear adjoint fields. -/
def lieAdjointInvariantDistributions : Submodule ℂ Distr :=
  ⨅ z : E, LinearMap.ker (linearFieldDistributionAction (continuousLieAdjoint (G := G) I z))

omit [CompleteSpace E] [I.Boundaryless] [T2Space G] [LieGroup I ∞ G] in
theorem mem_lieAdjointInvariantDistributions_iff (D : Distr) :
    D ∈ lieAdjointInvariantDistributions (G := G) I ↔
      IsLieAdjointInvariantDistribution (G := G) I D := by
  rw [lieAdjointInvariantDistributions, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space G] [LieGroup I ∞ G] in
theorem IsLieAdjointInvariantDistribution.euler {D : Distr}
    (hD : IsLieAdjointInvariantDistribution (G := G) I D) :
    IsLieAdjointInvariantDistribution (G := G) I (eulerDistributionAction D) := by
  intro z
  let Z := continuousLieAdjoint (G := G) I z
  let S := linearFieldDistributionAction (Ω := (⊤ : Opens E)) Z
  have h := commute_linearFieldDistributionAction (Ω := (⊤ : Opens E)) (Commute.one_right Z)
  have hzero : S D = 0 := hD z
  change S (eulerDistributionAction D) = 0
  calc
    S (eulerDistributionAction D) = eulerDistributionAction (S D) :=
      LinearMap.congr_fun h.eq D
    _ = 0 := by rw [hzero, map_zero]

theorem normalizedAdjointChart_aeval_euler {x : 𝔤} (d : NilpotentNormalEulerData x)
    {P W : Submodule ℝ E} (hW : (W : Submodule ℝ 𝔤) = d.normal)
    {e : OpenPartialHomeomorph (P × W) E}
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (heq : EqOn (adjointNormalSlice (G := G) I x P W) e e.source)
    (L : (P × W) ≃L[ℝ] E) {U : Opens P} {V : Opens W}
    (hΩ : productTestDomain U V ≤ chartSource e)
    (D : Distr) (hD : IsLieAdjointInvariantDistribution (G := G) I D)
    (q : ℝ[X]) (f : 𝓓(productTestDomain U V, ℝ)) :
    normalizedProductChartDistribution he hei L hΩ (aeval Euler q D) f =
      normalizedProductChartDistribution he hei L hΩ D
        (aeval (shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
          (LinearMap.trace ℝ d.normal d.dilation)) q f) := by
  let Ω := productTestDomain U V
  let S : End ℝ 𝓓(Ω, ℝ) :=
    shiftedNormalEulerTest (nilpotentNormalDilationCLM I d hW)
      (LinearMap.trace ℝ d.normal d.dilation)
  let T (D' : Distr) := normalizedProductChartDistribution he hei L hΩ D'
  have hp (n : ℕ) (D' : Distr) (hD' : IsLieAdjointInvariantDistribution (G := G) I D')
      (g : 𝓓(Ω, ℝ)) : T ((Euler ^ n) D') g = T D' ((S ^ n) g) := by
    induction n generalizing D' with
    | zero => simp only [pow_zero, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ Euler, Module.End.mul_apply]
      change T ((Euler ^ n) (eulerDistributionAction D')) g = _
      rw [ih _ (hD'.euler I), pow_succ' S, Module.End.mul_apply]
      exact normalizedAdjointChart_euler I d hW he hei heq L hΩ D' hD' _
  let R : Distr →ₗ[ℝ] 𝓓'(Ω, ℂ) :=
    { toFun := T
      map_add' := fun _ _ => by apply DFunLike.ext; intro g; rfl
      map_smul' := fun _ _ => by apply DFunLike.ext; intro g; rfl }
  change R (aeval Euler q D) f = (R D) (aeval S q f)
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    sum_apply, smul_apply]
  exact Finset.sum_congr rfl fun n _ => congrArg (q.coeff n • ·) (hp n D hD f)

/-- At an adjoint-nilpotent point in a Lie algebra with nondegenerate
Killing form, one neighborhood works for local Euler annihilation for
all infinitesimally invariant distributions supported in the nilpotent
rank bound at that point. The polynomial may depend on the distribution. -/
theorem exists_local_nilpotentEulerAnnihilation
    [Nontrivial E] [LieAlgebra.IsKilling ℝ 𝔤]
    {x : 𝔤} (hx : IsNilpotent (LieAlgebra.ad ℝ 𝔤 x)) :
    ∃ B : Opens E, x ∈ B ∧
      ∀ D : Distr, IsLieAdjointInvariantDistribution (G := G) I D →
        Distribution.IsVanishingOn D
          (adjointNilpotentRankSet (L := 𝔤) (finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range))ᶜ →
        ∃ q : ℝ[X], q.Monic ∧
          (∀ z : ℂ, q.eval₂ Complex.ofRealHom z = 0 →
            z = (z.re : ℂ) ∧ z.re < -(finrank ℝ E : ℝ) / 2) ∧
          Distribution.IsVanishingOn (aeval Euler q D) B := by
  obtain ⟨d⟩ := nilpotentNormalEulerData_nonempty x hx
  let W : Submodule ℝ E := d.normal
  let A₀ : E →ₗ[ℝ] E := LieAlgebra.ad ℝ 𝔤 x
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl A₀.ker
  obtain ⟨e, U, V, hU, hV, hΩ, heq, hiso⟩ :=
    exists_nilpotentAdjointSlice_chart I d hx hP
  let e₀ := e.toOpenPartialHomeomorph
  let L := adjointNormalSliceLinearEquiv I hP (W := W) d.isCompl_normal
  have he : ContDiffOn ℝ ∞ e₀ e₀.source := e.contMDiffOn_toFun.contDiffOn
  have hei : ContDiffOn ℝ ∞ e₀.symm e₀.target := e.contMDiffOn_invFun.contDiffOn
  obtain ⟨U₀, V₀, K, hp, hK₀, hK⟩ := exists_productTestDomain_subset_compact
    (p := (0 : P × W)) (show (0 : P × W) ∈ productTestDomain U V from ⟨hU, hV⟩)
  have hsmall : productTestDomain U₀ V₀ ≤ productTestDomain U V := hK₀.trans hK
  have hsub : productTestDomain U₀ V₀ ≤ chartSource e₀ := hsmall.trans hΩ
  let B : Opens E := ⟨e₀ '' (productTestDomain U₀ V₀ : Set (P × W)),
    (e₀.isOpen_image_iff_of_subset_source hsub).mpr (productTestDomain U₀ V₀).isOpen⟩
  have he0 : e₀ (0 : P × W) = x :=
    (heq (hsub hp)).symm.trans (adjointNormalSlice_zero (G := G) I x P W)
  refine ⟨B, ⟨0, hp, he0⟩, ?_⟩
  intro D hD hsupport
  let T := normalizedProductChartDistribution he hei L hΩ D
  have hT : Distribution.IsVanishingOn T {p : P × W | p.2 ≠ 0} := by
    apply isVanishingOn_normalizedProductChartDistribution he hei L hΩ D hsupport
    rintro y ⟨p, hp, rfl⟩
    exact fun hy => hp.1 ((hiso p hp.2).mp hy)
  let A := nilpotentNormalDilationCLM I d (W := W) rfl
  let b := LinearMap.trace ℝ d.normal d.dilation
  let eW := LinearEquiv.ofEq W d.normal rfl
  let c := d.basis.map eW.symm
  have hc (i : Fin (finrank ℝ d.normal)) : A (c i) = d.weight i • c i := by
    change eW.symm (d.dilation (eW (eW.symm (d.basis i)))) = d.weight i • eW.symm (d.basis i)
    rw [eW.apply_symm_apply, d.dilation_basis_eq, map_smul]
  let n := smoothDistributionCompactOrder T hK + 1
  let q := normalEulerPolynomial d.weight b n
  refine ⟨q, normalEulerPolynomial_monic _ _ _, ?_, ?_⟩
  · intro z hz
    have h := normalEulerPolynomial_root_real_le d.weight b n
      (fun i => (d.weight_pos i).le) hz
    let : Nontrivial 𝔤 := inferInstanceAs (Nontrivial E)
    have hb : (finrank ℝ E : ℝ) / 2 < b := d.half_finrank_lt_trace_dilation hx
    exact ⟨h.1, h.2.trans_lt (by linarith)⟩
  · apply isVanishingOn_chartImage_of_restrictProductChartDistribution_eq_zero e₀ hei he hsub
    apply restrictProductChartDistribution_eq_zero_of_normalized he hei L hsub
    rw [← normalizedProductChartDistribution_mono he hei L hΩ hsmall]
    apply DFunLike.ext
    intro f
    let g : 𝓓(productTestDomain U V, ℝ) := TestFunction.monoCLM ℝ f
    have hg : (g : P × W → ℝ) = f := by simp [g, hsmall]
    have hgK : tsupport g ⊆ K := by rw [hg]; exact f.tsupport_subset.trans hK₀
    change normalizedProductChartDistribution he hei L hΩ (aeval Euler q D) g = 0
    rw [normalizedAdjointChart_aeval_euler I d (W := W) rfl he hei heq L hΩ D hD]
    exact eval_aeval_normalEulerPolynomial_eq_zero A b c d.weight hc T hT hK g hgK

end Langlands.Archimedean
