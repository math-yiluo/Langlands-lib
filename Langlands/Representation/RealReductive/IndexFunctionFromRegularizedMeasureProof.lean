import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.Archimedean.DolbeaultCasimirVanishing
import Langlands.Representation.RealReductive.Bridge.BasicLineTrace
import Langlands.Representation.RealReductive.CasimirTensorData
import Langlands.Representation.RealReductive.IndexFunctionFromRegularizedMeasureStatement
import Langlands.Representation.RealReductive.KTypeCasimirDecomposition

/-!
# Index functions from regularized central measures: proof

Proof of `IndexFunctionFromRegularizedMeasureStatement`. The representation `E` of `K` is the
direct sum of the eigenspaces `E_c` of the `𝔨_ℂ`-part `Ω_𝔨 − Z` of the Casimir tensor. On an
irreducible representation on which the Casimir element acts by `c' ≠ c`, the Dolbeault index
of `E_c` vanishes, so the index density of `E_c` satisfies the hypothesis of
`RegularizedMeasureExistenceStatement` with the value `c`. The sum of the functions it gives
is an index function for `E`, because the index density of `E` is the sum of those of the
`E_c`.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
  MeasureTheory
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

section TraceSum

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : G →* (V →L[ℂ] V)} {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] {μ : Measure H}

/-- The trace on `H` only depends on the test function on `H`. -/
theorem HasTraceOn.congr {f f' : G → ℂ} {c : ℂ} (h : HasTraceOn π H μ f c)
    (hff' : ∀ x : H, f x = f' x) : HasTraceOn π H μ f' c := by
  obtain ⟨T, hT, hc, hI⟩ := h
  refine ⟨T, hT, hc, fun v => ?_⟩
  simp only [← hff']
  exact hI v

/-- The zero test function has trace `0`. -/
theorem hasTraceOn_zero : HasTraceOn π H μ (fun _ => 0) 0 := by
  refine ⟨0, isTraceClass_zero, operatorTrace_zero, fun v => ?_⟩
  simp

/-- Traces on `H` are additive in the test function. -/
theorem HasTraceOn.add {f f' : G → ℂ} {c c' : ℂ} (h : HasTraceOn π H μ f c)
    (h' : HasTraceOn π H μ f' c') : HasTraceOn π H μ (fun g => f g + f' g) (c + c') := by
  obtain ⟨T, hT, rfl, hI⟩ := h
  obtain ⟨T', hT', rfl, hI'⟩ := h'
  refine ⟨T + T', isTraceClass_add _ _ hT hT', operatorTrace_add _ _ hT hT', fun v => ?_⟩
  have hfun : (fun x : H => (f x + f' x) • π x v) =
      fun x : H => f x • π x v + f' x • π x v := funext fun x => add_smul _ _ _
  rw [hfun]
  exact ⟨(hI v).1.add (hI' v).1, by
    rw [integral_add (hI v).1 (hI' v).1, show (T + T') v = T v + T' v from rfl, (hI v).2,
      (hI' v).2]⟩

/-- Traces on `H` of a finite sum of test functions. -/
theorem HasTraceOn.finsetSum {ι : Type*} (s : Finset ι) {f : ι → G → ℂ} {c : ι → ℂ}
    (h : ∀ i ∈ s, HasTraceOn π H μ (f i) (c i)) :
    HasTraceOn π H μ (fun g => ∑ i ∈ s, f i g) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTraceOn_zero
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

end TraceSum

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Index functions from regularized central measures.** -/
theorem indexFunctionFromRegularizedMeasure (R : RealReductiveGroup 𝔸 G) :
    IndexFunctionFromRegularizedMeasureStatement.{u, v, w, w₂} R := by
  intro hRME hIMT hIDS hconn hG hzero Hg E _ _ _ σK σ hσ μ hμ W hW
  obtain ⟨N, Y, s, hY, hs⟩ := R.exists_adapted_orthonormal_basis
  have hsym := RealReductiveGroup.sum_casimirLeft_tmul_comm (R := R) Y s
  have hinv := RealReductiveGroup.sum_lie_casimirLeft_tmul_eq_zero hY hs
  have hK := RealReductiveGroup.sum_pairAdjoint_casimirLeft_tmul hY hs
  set a := R.casimirLeft Y s with ha
  set b := R.casimirRight Y with hb
  set T : Module.End ℂ E := UniversalEnvelopingAlgebra.lift ℂ σ (Hg.casimirKPart a b) with hT
  have hU : ∀ (c : ℂ) (k : R.maximalCompact), ∀ e ∈ T.eigenspace c, σK k e ∈ T.eigenspace c :=
    fun c k e he => hσ.mem_eigenspace_lift_casimirKPart Hg hK c k he
  have hUσ : ∀ (c : ℂ) (X : R.harishChandraPair.kAlgebra), ∀ e ∈ T.eigenspace c,
      σ X e ∈ T.eigenspace c :=
    fun c X e he => hσ.apply_mem (hU c) X he
  -- the restriction of `(σ_K, σ)` to the eigenspace `E_c`
  let σKc : ∀ c : ℂ, Representation ℂ R.maximalCompact (T.eigenspace c) :=
    fun c => restrictRepresentation σK (T.eigenspace c) (hU c)
  let σc : ∀ c : ℂ, R.harishChandraPair.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (T.eigenspace c) :=
    fun c => restrictLieHom σ (T.eigenspace c) (hUσ c)
  have hσc : ∀ c, R.IsKTypeDifferential (σKc c) (σc c) := fun c => hσ.restrict _ (hU c)
  have hTc : ∀ c, UniversalEnvelopingAlgebra.lift ℂ (σc c) (Hg.casimirKPart a b) =
      c • (1 : Module.End ℂ (T.eigenspace c)) :=
    fun c => RealReductiveGroup.lift_restrictLieHom_casimirKPart Hg c (hUσ c)
  -- each index density `φ_{E_c}` has a regularization
  have key : ∀ c : ℂ, ∃ f : G → ℂ,
      (letI := moduleNormedRing 𝔸
       letI := moduleNormedAlgebra 𝔸
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧
      HasCompactSupport f ∧ tsupport f ⊆ W ∧
      (Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
        fun g : G => f ((p.1 : G) * g * (p.2 : G)))).FG ∧
      ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
        ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
          (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
          (h : IsHarishChandraModuleOf R V.toFrechet ρ dπ),
          (GKModule.ofRepresentation V.toFrechet ρ dπ h).HasFiniteLength →
          ∃ t : ℂ, HasTraceOn V.action R.maximalCompact R.maximalCompactHaar
              (R.indexDensity Hg (σKc c)) t ∧
            HasTraceOn V.action R.zeroGroup μ f t := by
    intro c
    obtain ⟨-, hIDSb, hIDSc, hIDSd⟩ := hIDS Hg (T.eigenspace c) (σKc c)
    refine hRME hconn hG hzero N Y s hY hs (R.indexDensity Hg (σKc c)) (hIDSb (hσc c).1)
      hIDSc hIDSd c ?_ μ hμ W hW
    intro V hV ρ dπ h _ c' hc' hne
    obtain ⟨hfin, htr⟩ := hIMT Hg (T.eigenspace c) (σKc c) (σc c) (hσc c) V hV ρ dπ h
    have hΩ : casimirOperator a b dπ - c • (1 : Module.End ℂ _) =
        (c' - c) • (1 : Module.End ℂ _) := by
      ext x
      rw [ha, hb, RealReductiveGroup.casimirOperator_casimirLeft]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hc' x,
        sub_smul]
    have hbij : Function.Bijective ⇑(casimirOperator a b dπ -
        c • (1 : Module.End ℂ (harishChandraSpace R V.toFrechet))) := by
      rw [hΩ]
      have hne' : c' - c ≠ 0 := sub_ne_zero.mpr hne
      refine ⟨fun x y hxy => ?_, fun y => ⟨(c' - c)⁻¹ • y, ?_⟩⟩
      · simp only [LinearMap.smul_apply, Module.End.one_apply] at hxy
        exact smul_right_injective _ hne' hxy
      · simp only [LinearMap.smul_apply, Module.End.one_apply, smul_smul,
          mul_inv_cancel₀ hne', one_smul]
    have h0 := (dolbeaultCasimirVanishing Hg hsym hinv hK (σKc c) (σc c) c (hTc c) ρ dπ
      h.2.2.2.2.2 hbij).2 hfin
    rwa [h0, Int.cast_zero] at htr
  choose f hfsm hfc hfW hfK hftr using key
  -- the finitely many eigenvalues
  have hN : {c : ℂ | T.eigenspace c ≠ ⊥}.Finite :=
    (Module.End.finite_hasEigenvalue T).subset fun c hc => Module.End.hasEigenvalue_iff.mpr hc
  set S := hN.toFinset with hS
  have hsub : tsupport (fun g => ∑ c ∈ S, f c g) ⊆ ⋃ c ∈ S, tsupport (f c) :=
    closure_minimal ((Finset.support_sum S f).trans
      (Set.biUnion_mono subset_rfl fun c _ => subset_tsupport (f c)))
      (isClosed_biUnion_finset fun c _ => isClosed_tsupport (f c))
  refine ⟨fun g => ∑ c ∈ S, f c g, ?_, ?_, ?_, ?_, ?_⟩
  · let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    exact contMDiff_finsetSum fun c _ => hfsm c
  · exact (S.isCompact_biUnion fun c _ => hfc c).of_isClosed_subset (isClosed_tsupport _) hsub
  · exact hsub.trans (Set.iUnion₂_subset fun c _ => hfW c)
  · refine Submodule.FG.of_le (Submodule.fg_biSup S _ fun c _ => hfK c) ?_
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    have hsum : (fun g : G => ∑ c ∈ S, f c ((p.1 : G) * g * (p.2 : G))) =
        ∑ c ∈ S, fun g : G => f c ((p.1 : G) * g * (p.2 : G)) := by
      ext g
      simp [Finset.sum_apply]
    dsimp only
    rw [hsum]
    refine Submodule.sum_mem _ fun c hc => ?_
    exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc
      (Submodule.subset_span ⟨p, rfl⟩))
  · intro V hV ρ dπ h hfl
    have ht := fun c => hftr c V hV ρ dπ h hfl
    choose t ht1 ht2 using ht
    -- the index density of `E` is the sum of those of the `E_c`
    have hφ : ∀ k : R.maximalCompact,
        (fun g => ∑ c ∈ S, R.indexDensity Hg (σKc c) g) (k : G) = R.indexDensity Hg σK (k : G) := by
      intro k
      have hmaps : ∀ c, Set.MapsTo (σK k⁻¹) (T.eigenspace c) (T.eigenspace c) :=
        fun c e he => hU c k⁻¹ e he
      have htrace := LinearMap.trace_eq_sum_trace_restrict'
        (hσ.isInternal_eigenspace_lift_casimirKPart Hg hK) hN hmaps
      simp only [(hIDS Hg E σK).1 k, fun c => (hIDS Hg (T.eigenspace c) (σKc c)).1 k, htrace,
        Finset.sum_mul, ← hS]
      rfl
    have hsumK := (HasTraceOn.finsetSum S fun c _ => ht1 c).congr hφ
    have hE := (hIMT Hg E σK σ hσ V hV ρ dπ h).2
    rw [← hsumK.unique hE]
    exact HasTraceOn.finsetSum S fun c _ => ht2 c

end Langlands.RealReductive
