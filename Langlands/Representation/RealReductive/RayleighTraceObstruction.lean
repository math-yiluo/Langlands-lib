import Langlands.Analysis.RayleighWordValues
import Langlands.Representation.RealReductive.TracePowerCoordinates

/-! # The trace obstruction to small auxiliary tests at unit energy -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Filter _root_.Topology
open scoped TensorProduct

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {d : ℕ} {Y : Module.Basis (Fin d) ℝ R.lieAlgebra} {s : Fin d → ℝ}
  {N V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D : RayleighSystem N (Fin d) V H} {P : Filter N} {L : N → V →ₗ[ℝ] W}

/-- The sum of squared norms of the operators after changing basis by the
inverse adjoint action. -/
def translatedRayleighEnergy (Y : Module.Basis (Fin d) ℝ R.lieAlgebra)
    (D : RayleighSystem N (Fin d) V H) (g : G) (n : N) (v : V) : ℝ :=
  ∑ i, ‖D.incl (∑ j, R.lieTraceForm (Y j) (R.adjoint g⁻¹ (Y i)) • D.op j n v)‖ ^ 2

variable {F : Filter (N × V)} {a : Fin d → ℝ}

theorem tendsto_translatedRayleighEnergy (Y : Module.Basis (Fin d) ℝ R.lieAlgebra)
    (hu : Tendsto (fun x => ‖D.incl x.2‖ ^ 2) F (𝓝 1))
    (ha : ∀ i, D.HasValue F (fun x => D.op i x.1 x.2) (a i)) (g : G) :
    Tendsto (fun x => translatedRayleighEnergy Y D g x.1 x.2) F
      (𝓝 (∑ i, (∑ j, R.lieTraceForm (Y j) (R.adjoint g⁻¹ (Y i)) * a j) ^ 2)) := by
  apply tendsto_finsetSum
  intro i _
  have hv := RayleighSystem.HasValue.sum Finset.univ fun j _ =>
    (ha j).smul (R.lieTraceForm (Y j) (R.adjoint g⁻¹ (Y i)))
  simpa only [sq_abs] using (hv.tendsto_norm hu).pow 2

section Representation

variable [Module ℂ V] [IsScalarTower ℝ ℂ V]
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ι𝔤" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

/-- The trace of the scaled enveloping matrix power acts asymptotically by
the regular trace of the signed vector to that power. -/
theorem hasValue_tracePowerElement (Y : Module.Basis (Fin d) ℝ R.lieAlgebra) (s : Fin d → ℝ)
    (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V) (z : N → ℂ)
    (hop : ∀ i n v, D.op i n v = z n • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (ha : ∀ i, D.HasValue F (fun x => D.op i x.1 x.2) (a i)) (m : ℕ) :
    D.HasValue F (fun x => (z x.1 ^ m) • φ (tracePowerElement Y s m) x.2)
      (regularTrace A ((signedTraceVector Y s a : A) ^ m)) := by
  let M := (envelopingTraceMatrix Y s).map φ
  have hm (n : N) (p q : Fin (Module.finrank ℝ A)) (v : V) :
      (z n • M) p q • v = ∑ i, (s i * regularMatrix (Y i : A) p q) • D.op i n v := by
    simp only [M, Matrix.smul_apply, Matrix.map_apply, envelopingTraceMatrix,
      traceMatrix_apply, map_sum, map_smul, Module.End.smul_def, LinearMap.smul_apply,
      LinearMap.sum_apply, Finset.smul_sum, hop]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, ← IsScalarTower.algebraMap_smul ℂ (s i * regularMatrix (Y i : A) p q)]
    rfl
  have ht := RayleighSystem.hasValue_trace_pow ha (fun n => z n • M)
    (regularMatrix (signedTraceVector Y s a : A))
    (fun p q i => s i * regularMatrix (Y i : A) p q) hm (regularMatrix_signedTraceVector a) m
  simp only [smul_pow, Matrix.trace_smul, Module.End.smul_def, LinearMap.smul_apply,
    regularMatrix_trace_pow, M, ← map_trace_pow] at ht
  exact ht

/-- If the scaling tends to zero and the center acts by scalars, the scaled
trace powers force every positive regular trace of the limiting vector to vanish. -/
theorem regularTrace_pow_eq_zero_of_hasValue [F.NeBot]
    (hY : InfinitesimalBound.IsAdapted Y s) (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V) (z : N → ℂ)
    (hop : ∀ i n v, D.op i n v = z n • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (hnorm : ∀ (c : ℂ) v, ‖D.incl (c • v)‖ = ‖c‖ * ‖D.incl v‖)
    (hφ : ∀ u ∈ R.envelopingCenter, ∃ c : ℂ, ∀ v, φ u v = c • v)
    (hz : Tendsto (fun x => z x.1) F (𝓝 0))
    (hu : Tendsto (fun x => ‖D.incl x.2‖ ^ 2) F (𝓝 1))
    (ha : ∀ i, D.HasValue F (fun x => D.op i x.1 x.2) (a i)) (m : ℕ) :
    regularTrace A ((signedTraceVector Y s a : A) ^ (m+1)) = 0 := by
  obtain ⟨c, hc⟩ := hφ _ (tracePowerElement_mem_envelopingCenter hY (m+1))
  apply (hasValue_tracePowerElement Y s φ z hop ha (m+1)).eq_zero hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [hc, hnorm]
  have hv := (RayleighSystem.HasValue.self D F).tendsto_norm hu
  simpa only [zero_pow (Nat.succ_ne_zero m), norm_zero, zero_mul] using
    ((hz.pow (m+1)).norm.mul (hv.const_mul ‖c‖))

/-- An asymptotic lower energy estimate on every inverse adjoint translate
rules out a nontrivial unit filter for a representation with scalar center. -/
theorem unitFilter_eq_bot_of_translatedRayleighEnergy
    (hY : InfinitesimalBound.IsAdapted Y s) (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V) (z : N → ℂ)
    (hop : ∀ i n v, D.op i n v = z n • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (hnorm : ∀ (c : ℂ) v, ‖D.incl (c • v)‖ = ‖c‖ * ‖D.incl v‖)
    (hφ : ∀ u ∈ R.envelopingCenter, ∃ c : ℂ, ∀ v, φ u v = c • v)
    (hz : Tendsto z P (𝓝 0)) {e : N → ℝ} (he : Tendsto e P (𝓝 0))
    (hmin : ∀ g : G, ∃ C : ℝ, ∀ᶠ n in P, ∀ v,
      ‖D.incl v‖ ^ 2 ≤ e n * ‖D.incl v‖ ^ 2 + translatedRayleighEnergy Y D g n v +
        C * ‖L n v‖ ^ 2) : D.unitFilter P L = ⊥ := by
  by_contra hn
  have : NeBot (D.unitFilter P L) := ⟨hn⟩
  obtain ⟨a, F, hF, hle, ha, hv⟩ := D.select_wordValues P L
  obtain ⟨hp, hu, hl, _, _⟩ := RayleighSystem.tendsto_unitFilter.mp (tendsto_id.mono_right hle)
  have ht := regularTrace_pow_eq_zero_of_hasValue hY φ z hop hnorm hφ (hz.comp hp) hu hv
  obtain ⟨g, hg⟩ := exists_adjoint_sum_sq_lt_one hY a ha ht
  obtain ⟨C, hC⟩ := hmin g
  have h₀ := (RayleighSystem.tendsto_wordKernel.mp hl []).norm
  rw [norm_zero] at h₀
  have hlim := (((he.comp hp).mul hu).add (tendsto_translatedRayleighEnergy Y hu hv g)).add
    ((h₀.pow 2).const_mul C)
  simp only [zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hlim
  apply hg.not_ge
  apply le_of_tendsto_of_tendsto hu hlim
  filter_upwards [hp.eventually hC] with x hx
  exact hx x.2

end Representation

end Langlands.RealReductive.RealReductiveGroup
