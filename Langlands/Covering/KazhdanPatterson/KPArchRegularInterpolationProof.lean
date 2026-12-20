import Langlands.Covering.KazhdanPatterson.KPArchRegularInterpolationStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularGraphProof
import Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityProof
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof

/-! # Interpolation in the graph of regular pullback -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis KPArchRadial
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open KTheory NumberField _root_.MeasureTheory Filter
open scoped Classical _root_.Topology Manifold ContDiff
attribute [local instance] trivialCoefficientAction
attribute [local irreducible] IsTraceClass operatorTrace

private theorem affine_interpolation {ι T : Type} [Finite ι] [AddCommGroup T] [Module ℂ T]
    (L : ι → T →ₗ[ℂ] ℂ) (d : ℕ → T) (b : T)
    (h : ∀ i, Tendsto (fun m => L i (d m)) atTop (𝓝 (L i b))) :
    ∃ (S : Finset ℕ) (c : ℕ → ℂ), (∑ m ∈ S, c m) = 1 ∧
      ∀ i, L i (∑ m ∈ S, c m • d m) = L i b := by
  let := Fintype.ofFinite ι
  let v (t : T) : Option ι → ℂ := fun k => k.elim 1 (fun i => L i t)
  let F := Finsupp.linearCombination ℂ (v ∘ d)
  have hv : Tendsto (v ∘ d) atTop (𝓝 (v b)) := by
    apply tendsto_pi_nhds.mpr
    rintro (_ | i)
    · exact tendsto_const_nhds
    · exact h i
  have hm : v b ∈ F.range := by
    apply F.range.closed_of_finiteDimensional.mem_of_tendsto hv
    refine Eventually.of_forall fun m => ⟨Finsupp.single m 1, ?_⟩
    simp only [F, Finsupp.linearCombination_single, one_smul]
  obtain ⟨a, ha⟩ := hm
  refine ⟨a.support, a, ?_, fun i => ?_⟩
  · simpa [F, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, v] using
      congrFun ha none
  · simpa [F, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, v, map_sum] using
      congrFun ha (some i)

/-- The extra constant coordinate keeps the cutoff coefficients normalized. -/
theorem kpArchRegularInterpolation : KPArchRegularInterpolationStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ p j U E _ _ _ _ _ _ _ _ _ μ _ b hb I J _ _ Θ hΘ π N
  obtain ⟨hp, -, -, hcomp, -⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : Finite (ConnectedComponents Γ) := hcomp
  have hc := kpArchCharacterDensity K 2 p hp
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc.1
  obtain ⟨M, hM, -, happrox⟩ := kpArchRegularGraph K n hζ C E
  obtain ⟨D, u, hd, ht⟩ := happrox b hb
  choose Φ hΦ htrace using fun l => hc.2.2 μ E (π l)
  let T := ManifoldTestFunction 𝓘(ℝ, E) Γ
  let Ψ := Sum.elim Θ Φ
  have hi (i : I ⊕ J) : LocallyIntegrable (Ψ i) μ := by
    cases i with
    | inl k => exact hΘ k
    | inr k => exact hΦ k
  have hint (i : I ⊕ J) (a : T) : Integrable (fun x => a.val x * Ψ i x) μ :=
    (hi i).integrable_smul_left_of_hasCompactSupport a.contMDiff.continuous a.hasCompactSupport
  let L (i : I ⊕ J) : T →ₗ[ℂ] ℂ := {
    toFun a := ∫ x, a.val x * Ψ i x ∂μ
    map_add' a w := by
      change (∫ x, (a.val x + w.val x) * Ψ i x ∂μ) = _
      simp only [add_mul]
      exact integral_add (hint i a) (hint i w)
    map_smul' z a := by
      change (∫ x, (z * a.val x) * Ψ i x ∂μ) = z * ∫ x, a.val x * Ψ i x ∂μ
      simp only [mul_assoc, integral_const_mul] }
  have hshift : Tendsto (fun m : ℕ => N + m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m N) tendsto_id
  obtain ⟨S, c, hs, hL⟩ := affine_interpolation L (fun m => D (N + m)) b
    (fun i => (ht μ (Ψ i) (hi i)).comp hshift)
  let d : T := ∑ m ∈ S, c m • D (N + m)
  have hmem : d ∈ M.map (LinearMap.fst ℂ T (SmoothCompactKernel K 2)) := by
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
    exact ⟨(D (N + m), u (N + m)), (hd (N + m)).1, rfl⟩
  obtain ⟨⟨d', w⟩, hw, he⟩ := hmem
  change d' = d at he
  subst d'
  obtain ⟨ha, hr, hw'⟩ := (hM d w).mp hw
  have hval (x : Γ) : d.val x =
      (∑ m ∈ S, c m * (kpArchRegularCutoff (N + m) (p x) : ℂ)) * b.val x := by
    let e : T →ₗ[ℂ] ℂ := (LinearMap.proj x).comp (manifoldTestFunctions 𝓘(ℝ, E) Γ).subtype
    change e (∑ m ∈ S, c m • D (N + m)) = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smul]
    change c m * (D (N + m)).val x = _
    rw [(hd _).2.2.1, mul_assoc]
  refine ⟨S, c, d, w, hs, hval, ha, ?_, hr, hw', fun i => hL (.inl i), fun l => ?_⟩
  · rw [show d.val = (fun x => ∑ m ∈ S, c m * (kpArchRegularCutoff (N + m) (p x) : ℂ)) *
        b.val from funext hval]
    exact tsupport_mul_subset_right
  · rw [(htrace l d).2, (htrace l b).2]
    exact hL (.inr l)

end Langlands.KazhdanPatterson
