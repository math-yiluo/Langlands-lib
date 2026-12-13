import Langlands.Representation.Archimedean.CoverRayleighDefect
import Langlands.Representation.Archimedean.CompactOrbitTest
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

/-! # A positive test bound on unit vectors of bounded energy -/
/-! # Spectral and dense range properties for the Frobenius test -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open Filter Set
open scoped InnerProductSpace Topology TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open Langlands.Analysis.LocallyFiniteSymmetric
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]
local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "L" => d.rayleighTest ν μ
local notation "Topr" => d.rayleighNormal ν μ hP
private local instance : InnerProductSpace ℝ π.Space := InnerProductSpace.rclikeToReal ℂ _

variable {n : ℕ} {Y : Module.Basis (Fin n) ℝ R.lieAlgebra} {s : Fin n → ℝ}
local notation "S" => R.coverRayleighSystem p hp π Y
local notation "U" => R.coverRayleighOp p hp π
local notation "Dop" => R.coverCompactFiniteLieAction p hp π

section Displacement
omit [MeasurableSpace E] [BorelSpace E] [CompactSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]

include hp in
private theorem eventually_coverExp {q : R.lieAlgebra → Prop} (hq : ∀ᶠ X in 𝓝 0, q X) :
    ∀ᶠ k : K in 𝓝 1, ∃ X, q X ∧ R.coverExp p X = k := by
  let e := R.expChart 1
  have he : (1 : G) ∈ e.source := R.expChartedSpace.mem_chart_source 1
  have ht : Tendsto (fun k : K => p (k : E)) (𝓝 1) (𝓝 1) := by
    simpa [Function.comp_def] using (hp.isLocalHomeomorph.continuous.comp continuous_subtype_val).tendsto (1 : K)
  have hx : Tendsto (fun k : K => e (p (k : E))) (𝓝 1) (𝓝 0) := by
    rw [← R.expChart_self 1]
    exact (e.continuousAt he).tendsto.comp ht
  have hy : Tendsto (fun k : K => R.coverExp p (e (p (k : E)))) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_def, R.coverExp_zero p hp] using ((R.continuous_coverExp p hp).tendsto 0).comp hx
  have hv : (hp.isLocalHomeomorph.localInverseAt 1).target ∈ 𝓝 (1 : E) :=
    (hp.isLocalHomeomorph.localInverseAt 1).open_target.mem_nhds
      hp.isLocalHomeomorph.self_mem_localInverseAt_target
  filter_upwards [hx.eventually hq, ht (e.open_source.mem_nhds he), hy hv,
    (continuous_subtype_val.tendsto (1 : K)) hv] with k hk hke hkx hkv
  refine ⟨e (p k), hk, hp.isLocalHomeomorph.injOn_localInverseAt_target hkx hkv ?_⟩
  rw [R.project_coverExp p hp]
  have h := e.left_inv hke
  rwa [R.expChart_symm_apply, one_mul] at h

omit [IsTopologicalGroup E] in
private theorem action_norm (g : E) (x : π.Space) : ‖π.action g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), π.unitary, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private theorem displacement_coverExp (X : R.lieAlgebra) (v : V) :
    ‖π.action (R.coverExp p X) (j v) - j v‖ ≤ ‖j (U X v)‖ := by
  let := R.coverChartedSpace p hp
  let F (t : ℝ) := π.action (R.coverExp p (t • X)) (j v)
  let F' (t : ℝ) := π.action (R.coverExp p (t • X)) (j (Dop (1 ⊗ₜ[ℝ] X) v))
  have hd (t : ℝ) : HasDerivAt F (F' t) t := by
    unfold F'
    rw [R.coverCompactFiniteLieAction_real]
    exact R.hasDerivAt_coverExp_orbit p hp π.action (j v) X t v.val.property
  have hn (t : ℝ) : ‖F' t‖ ≤ ‖j (U X v)‖ := by
    unfold F' coverRayleighOp
    rw [action_norm, LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_I, one_mul]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := F')
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hn t)
  simpa only [F, one_smul, zero_smul, R.coverExp_zero p hp, map_one, one_apply_eq_self] using h

/-- Sum of the squared norms of the symmetric Lie operators. -/
def rayleighEnergy (p : E →* G) (hp : IsFiniteCentralCover p)
    (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p))
    (Y : Module.Basis (Fin n) ℝ R.lieAlgebra) (v : R.coverCompactFinitePart p hp π) : ℝ :=
  ∑ i, ‖R.coverCompactFiniteInclusion p hp π (R.coverRayleighOp p hp π (Y i) v)‖ ^ 2

private theorem exists_displacement_nhds (hY : InfinitesimalBound.IsAdapted Y s) (B : ℝ) :
    ∃ O ∈ 𝓝 (1 : K), ∀ v : V, ‖j v‖ = 1 → rayleighEnergy p hp π Y v ≤ B →
      j v ∈ smallDisplacementSet K π.action O := by
  let b (X : R.lieAlgebra) := ∑ i, ‖Y.repr X i‖ * Real.sqrt B
  have hc : Continuous b := continuous_finsetSum _ fun i _ =>
    (Y.coord i).continuous_of_finiteDimensional.norm.mul continuous_const
  have hq : ∀ᶠ X in 𝓝 0, b X < 1 / 4 := hc.continuousAt (gt_mem_nhds (by norm_num [b]))
  refine ⟨{k : K | ∃ X, b X < 1 / 4 ∧ R.coverExp p X = k},
    eventually_coverExp (p := p) (hp := hp) hq, fun v hv hB => ⟨hv, ?_⟩⟩
  rintro k ⟨X, hX, he⟩
  rw [← he]
  apply (displacement_coverExp X v).trans
  refine le_trans ?_ hX.le
  rw [R.coverRayleighOp_eq_sum p hp π hY, map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hi : ‖j (U (Y i) v)‖ ^ 2 ≤ B :=
    (Finset.single_le_sum (f := fun a => ‖j (U (Y a) v)‖ ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)).trans hB
  change ‖(S).incl (R.lieTraceForm (Y i) X • (S).op i () v)‖ ≤ ‖Y.repr X i‖ * _
  rw [map_smul, norm_smul, repr_eq_lieTraceForm hY.orthonormal]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hi) (norm_nonneg _)

end Displacement

private theorem surjective_of_stable {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Module.End ℂ M) (hi : Injective A)
    (hf : ∀ u, ∃ N : Submodule ℂ M, FiniteDimensional ℂ N ∧ u ∈ N ∧ ∀ w ∈ N, A w ∈ N) :
    Surjective A := by
  intro v
  obtain ⟨N, hfin, hv, hU⟩ := hf v
  have hinj : Injective (A.restrict hU) := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
  exact ⟨u, congrArg Subtype.val hu⟩

theorem rayleighNormal_surjective : Surjective (Topr) := by
  have hi : Injective (Topr) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he := d.inner_rayleighNormal_real ν μ hP v
    rw [hv, map_zero, inner_zero_left] at he
    apply d.rayleighTest_injective ν μ hP
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  apply surjective_of_stable Topr hi
  intro v
  obtain ⟨M, hM, hv, _, h⟩ := exists_coverCompactFinite_block ν μ v
  exact ⟨M, hM, hv, h Topr (d.rayleighNormal_compact ν μ hP)⟩

include hP in
/-- The compact Frobenius test has a strictly positive lower bound in squared
norm on unit vectors satisfying any fixed upper bound on the Lie energy. -/
theorem exists_rayleighTest_lower_bound (hY : InfinitesimalBound.IsAdapted Y s) (B : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ v : V, ‖j v‖ = 1 → rayleighEnergy p hp π Y v ≤ B → b ≤ ‖L v‖ ^ 2 := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  have hd : DenseRange (fun v => j (Topr v)) := by
    have hd' : Dense (Set.range j) := R.denseRange_coverCompactFiniteInclusion p hp π ν μ
    apply hd'.mono
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := d.rayleighNormal_surjective ν μ hP v
    exact ⟨u, rfl⟩
  obtain ⟨O, hO, ho⟩ := exists_displacement_nhds (p := p) (hp := hp) (π := π) hY B
  obtain ⟨b, hb, h⟩ := exists_test_bound_smallDisplacement K ν π.action j (fun v => j (Topr v)) L
    π.continuous_action π.admissible (fun k x => action_norm (π := π) k x)
    hd (d.inner_rayleighNormal ν μ hP) hO
  exact ⟨b, hb, fun v hv hB => h v (ho v hv hB)⟩

local notation "Δ" => R.coverRayleighLaplacian p hp π Y

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace (R.coverMaximalCompact p)]
    [SecondCountableTopology (R.coverMaximalCompact p)] in
private theorem power_apply (m : ℕ) (u : V) :
    ((1 + (S).laplace ()) ^ m : Module.End ℝ V) u = ((1 + Δ) ^ m : Module.End ℂ V) u := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
      LinearMap.add_apply, LinearMap.add_apply, R.coverRayleighLaplacian_apply]
    rfl

include hP in
/-- A power of the shifted positive Laplacian in the compact test norm
controls the original Hilbert norm on all compact-finite vectors. -/
theorem exists_rayleighTest_power_bound (hR : R.IsInnerType)
    (hY : InfinitesimalBound.IsAdapted Y s) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ u : V,
      ‖j u‖ ≤ C * ‖L (((1 + Δ) ^ m : Module.End ℂ V) u)‖ := by
  let := InnerProductSpace.rclikeToReal ℂ (Lp d.inducing.Space 2 ν)
  obtain ⟨a, ha, hs⟩ := d.almostSymmetric_rayleighTest ν μ hP hR Y
  have hn (z : ℂ) (v : V) : ‖j (z • v)‖ = ‖z‖ * ‖j v‖ := by rw [map_smul, norm_smul]
  have hl (z : ℂ) (v : V) : ‖L (z • v)‖ = ‖z‖ * ‖L v‖ := by rw [map_smul, norm_smul]
  have hi : Injective j := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨m, C, hC, h⟩ := exists_power_bound_of_weakRayleighTranslates (D := S)
    (J := (L).restrictScalars ℝ) (T := (Topr).restrictScalars ℝ) hY
    (R.coverCompactFiniteEnvelopingAction p hp π) (fun _ _ => rfl) hn
    (coverCompactFinite_center_scalar ν μ hR hP) hl ha hs hi
    (hasEigenExpansion_coverRayleighSystem ν μ hP hR hY)
    (d.laplaceSymmetric_rayleighTest ν μ hP hR hY) (d.inner_rayleighNormal_real ν μ hP)
    (d.denseRange_rayleighPencil ν μ hP hR hY) (d.exists_rayleighTest_lower_bound ν μ hP hY)
    (d.hasWeakRayleighTranslates_test ν μ hP hR hY)
  refine ⟨m, C, hC, fun u => ?_⟩
  rw [← power_apply]
  exact h u

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
