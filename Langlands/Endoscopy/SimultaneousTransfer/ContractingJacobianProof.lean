import Langlands.Endoscopy.SimultaneousTransfer.ContractingJacobian
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
universe u v w z

section Radical
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (A : H ≃ₜ* H) (V : OpenSubgroup H) (hV : IsCompact (V : Set H))
    (hs : ∀ u ∈ V, A u ∈ V) (ht : ∀ u, Tendsto (fun n : ℕ => A^[n] u) atTop (𝓝 1))

omit [T2Space H] in
include hV in
private theorem compact_right {x : H} (hx : x ∈ V) : μ.map (· * x) = μ := by
  have hpre : (· * x) ⁻¹' (V : Set H) = V := by
    ext y
    exact V.mul_mem_cancel_right hx
  have h₀ : μ V ≠ 0 := V.isOpen.measure_ne_zero μ ⟨1,V.one_mem⟩
  have hmap : (μ.map (· * x)) V = μ V := by
    rw [Measure.map_apply (measurable_mul_const _) V.isOpen.measurableSet, hpre]
  have h := Measure.isMulLeftInvariant_eq_smul (μ.map (· * x)) μ
  set s := (μ.map (· * x)).haarScalarFactor μ
  have hs' : (s : ℝ≥0∞) * μ V = 1 * μ V := by
    have h1 := congrArg (fun ν : Measure H => ν V) h
    simp only [Measure.smul_apply, Measure.nnreal_smul_coe_apply] at h1
    rw [one_mul, ← h1, hmap]
  have hs1 : s = 1 := by
    exact_mod_cast (ENNReal.mul_left_inj h₀ hV.measure_lt_top.ne).mp hs'
  rw [h, hs1, one_smul]

omit [T2Space H] in
include hV in
private theorem integral_level_mul (a b : H) (ha : a ∈ V) (hb : b ∈ V) (f : H → ℝ) :
    (∫ x in V, f (a * x * b) ∂μ) = ∫ x in V, f x ∂μ := by
  let e := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight b)
  have hpre : e ⁻¹' (V : Set H) = V := by
    ext x
    change a * x * b ∈ V ↔ x ∈ V
    exact (V.mul_mem_cancel_right hb).trans (V.mul_mem_cancel_left ha)
  have hmap : μ.map e = μ := by
    change μ.map ((· * b) ∘ (a * ·)) = μ
    rw [← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, compact_right μ V hV hb]
  have hp : MeasurePreserving e (μ.restrict V) (μ.restrict V) := by
    refine ⟨e.measurable, ?_⟩
    simpa only [hmap, hpre] using (Measure.restrict_map (μ := μ) e.measurable
      V.isOpen.measurableSet).symm
  exact hp.integral_comp e.isClosedEmbedding.measurableEmbedding f

include hV hs ht in
private theorem map_lang_level :
    (μ.restrict V).map (fun u => u⁻¹ * A u) = μ.restrict V := by
  have : IsFiniteMeasure (μ.restrict V) := ⟨by simpa using hV.measure_lt_top (μ := μ)⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let F := fun x u : H => f (u⁻¹ * x * A u)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  let J := fun x => ∫ u in V, F x u ∂μ
  have hJ : Continuous J := continuous_parametric_integral_of_continuous hc hV
  have hstep (x : H) (hx : x ∈ V) : J x = J (A x) := by
    unfold J
    rw [← integral_level_mul μ V hV x 1 hx V.one_mem (F x)]
    congr 1
    funext u
    simp only [F, mul_one, mul_inv_rev, map_mul, mul_assoc, inv_mul_cancel_left]
  have he (x : H) (hx : x ∈ V) : J x = J 1 := by
    have hiter (n : ℕ) : J (A^[n] x) = J x ∧ A^[n] x ∈ V := by
      induction n with
      | zero => exact ⟨rfl, hx⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨(hstep _ ih.2).symm.trans ih.1, hs _ ih.2⟩
    have hlim : Tendsto (fun n : ℕ => J (A^[n] x)) atTop (𝓝 (J 1)) :=
      hJ.continuousAt.tendsto.comp (ht x)
    simp_rw [fun n => (hiter n).1] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hinner (u : H) (hu : u ∈ V) : (∫ x in V, F x u ∂μ) = ∫ x in V, f x ∂μ :=
    integral_level_mul μ V hV _ _ (V.inv_mem hu) (hs u hu) f
  have hint : Integrable (Function.uncurry F) ((μ.restrict V).prod (μ.restrict V)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hV.prod hV)
  have heq : (∫ _ : H in V, J 1 ∂μ) = ∫ _ : H in V, (∫ x in V, f x ∂μ) ∂μ := by
    refine Eq.trans (setIntegral_congr_fun V.isOpen.measurableSet
      (g := J) (fun x hx => (he x hx).symm)) ?_
    exact (integral_integral_swap hint).trans (setIntegral_congr_fun V.isOpen.measurableSet hinner)
  have hpos : 0 < μ.real V := ENNReal.toReal_pos
    (V.isOpen.measure_ne_zero μ ⟨1,V.one_mem⟩) hV.measure_lt_top.ne
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at heq
  have he₁ := mul_left_cancel₀ hpos.ne' heq
  rw [integral_map (show Continuous (fun u : H => u⁻¹ * A u) by fun_prop).measurable.aemeasurable
    (show Continuous (fun x => f x) from f.continuous).aestronglyMeasurable]
  simpa only [J, F, mul_one] using he₁

include hV hs ht in
/-- The Lang map of a contraction preserves Haar measure, and the group is unimodular. -/
theorem map_lang_of_contraction :
    μ.IsMulRightInvariant ∧ μ.map (fun u => u⁻¹ * A u) = μ := by
  let W : ℕ → OpenSubgroup H := Nat.rec (motive := fun _ => OpenSubgroup H) V (fun _ B =>
    OpenSubgroup.comap A.toMonoidHom A.continuous B)
  have hc (n : ℕ) : IsCompact (↑(W n) : Set H) := by
    induction n with
    | zero => exact hV
    | succ n ih => exact A.toHomeomorph.isCompact_preimage.mpr ih
  have hst (n : ℕ) : ∀ u ∈ W n, A u ∈ W n := by
    induction n with
    | zero => exact hs
    | succ n ih => exact fun u hu => ih (A u) hu
  have hmo : Monotone (fun n => (↑(W n) : Set H)) := monotone_nat_of_le_succ hst
  have hcover (x : H) : ∃ n, x ∈ W n := by
    have he (n : ℕ) (u : H) : u ∈ W n ↔ A^[n] u ∈ V := by
      induction n generalizing u with
      | zero => rfl
      | succ n ih => exact ih (A u)
    obtain ⟨n,hn⟩ := ((ht x).eventually_mem (V.isOpen.mem_nhds V.one_mem)).exists
    exact ⟨n,(he _ _).mpr hn⟩
  constructor
  · constructor
    intro x
    obtain ⟨n,hn⟩ := hcover x
    exact compact_right μ (W n) (hc n) hn
  · have he (S : Set H) : μ S = ⨆ n, μ (S ∩ (↑(W n) : Set H)) := by
      have hm : Monotone (fun n => S ∩ (↑(W n) : Set H)) :=
        fun _ _ h => Set.inter_subset_inter_right _ (hmo h)
      rw [← hm.measure_iUnion]
      congr 1
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_left]
      exact ⟨fun h => ⟨h, hcover x⟩, And.left⟩
    ext S hS
    have hmeas : Measurable (fun u : H => u⁻¹ * A u) := by fun_prop
    rw [Measure.map_apply hmeas hS, he, he S]
    apply iSup_congr
    intro n
    have hn := congrArg (fun ν : Measure H => ν S)
      (map_lang_level μ A (W n) (hc n) (hst n) ht)
    simpa only [Measure.map_apply hmeas hS, Measure.restrict_apply (hmeas hS),
      Measure.restrict_apply hS] using hn

end Radical

/-- Contracting twisted adjoint action gives the commutator Jacobian for all Levi conjugates. -/
theorem contractingJacobian : ContractingJacobianStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ X _ M _ _ Y _ B C P p V hV hs ht
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨huni,hlang⟩ := map_lang_of_contraction P.du (P.adU p) V hV hs ht
  have hp := P.positive p
  refine ⟨huni, P.jacobian_of_map p _ (by positivity) ?_⟩
  let A := P.adU p
  have hA : Measurable A := A.continuous.measurable
  have he : A ∘ P.commutator p = (fun u => u⁻¹ * A u) := by
    funext u
    simp only [A, Function.comp_apply, commutator, map_mul, ContinuousMulEquiv.apply_symm_apply]
  have h₁ : (P.du.map (P.commutator p)).map A = P.du := by
    rw [Measure.map_map hA
      (show Continuous (P.commutator p) by unfold commutator; fun_prop).measurable, he]
    exact hlang
  have h₂ : (((((P.root p ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞)⁻¹ • P.du).map A) = P.du := by
    rw [Measure.map_smul _ hA.aemeasurable, ENNReal.coe_inv (by positivity), inv_inv,
      ENNReal.coe_pow, show P.du.map A = _ from P.modulus p, smul_smul,
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_smul]
  have hm (ν : Measure P.U) : (ν.map A).map A.symm = ν := by
    rw [Measure.map_map (show Measurable A.symm from A.symm.continuous.measurable) hA]
    simp
  simpa only [hm] using congrArg (Measure.map A.symm) (h₁.trans h₂.symm)

end Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart
