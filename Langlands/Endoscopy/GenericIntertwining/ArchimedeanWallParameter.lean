import Langlands.Analysis.Meromorphic.Exhaustion
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerAnalyticHelpers
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamber
import Langlands.Representation.RealReductive.SplitTracePositivity

/-! # Scalar wall parameters and transverse lines in the split dual -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Manifold _root_.Topology

namespace Langlands.Analysis.Meromorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pull back a one-variable factor on the full inverse image of its
analytic locus, allowing arbitrary values at its poles. -/
theorem isMeromorphicOn_wall {c : ℂ → ℂ} (hc : ∀ z, MeromorphicAt c z)
    (π : E →L[ℂ] ℂ) (hπ : Function.Surjective π) :
    IsMeromorphicOn 𝓘(ℂ, E) (c ∘ π) (π ⁻¹' {z | AnalyticAt ℂ c z}) := by
  have hd : Dense {z | AnalyticAt ℂ c z} := by
    intro z
    exact mem_closure_iff_frequently.mpr
      ((hc z).eventually_analyticAt.frequently.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ht⟩ := hπ 1
  have ho : IsOpenMap π := π.toLinearMap.isOpenMap_of_finiteDimensional hπ
  simpa only [zero_add, Function.comp_def] using
    isMeromorphicOn_comp_affine (e := c) (fun z _ => hc z) π
      ⟨t, ht.symm ▸ one_ne_zero⟩ 0 ((isOpen_analyticAt ℂ c).preimage π.continuous)
      (hd.preimage ho) (fun _ hz => by rw [zero_add]; exact hz)

/-- Products use a common domain even when the walls intersect. -/
theorem isMeromorphicOn_wall_prod {ι : Type*} (s : Finset ι) (c : ι → ℂ → ℂ)
    (π : ι → E →L[ℂ] ℂ) (hc : ∀ i ∈ s, ∀ z, MeromorphicAt (c i) z)
    (hπ : ∀ i ∈ s, Function.Surjective (π i)) :
    IsMeromorphicOn 𝓘(ℂ, E) (fun t => ∏ i ∈ s, c i (π i t))
      {t | ∀ i ∈ s, AnalyticAt ℂ (c i) (π i t)} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isMeromorphicOn_const (E := E) 1)
  | @insert i s hi ih =>
    have h₁ := isMeromorphicOn_wall (hc i (Finset.mem_insert_self _ _)) (π i)
      (hπ i (Finset.mem_insert_self _ _))
    have h₂ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => hπ j (Finset.mem_insert_of_mem hj))
    have hd : {t | ∀ j ∈ insert i s, AnalyticAt ℂ (c j) (π j t)} =
        π i ⁻¹' {z | AnalyticAt ℂ (c i) z} ∩ {t | ∀ j ∈ s, AnalyticAt ℂ (c j) (π j t)} := by
      ext t
      simp
    simp only [hd, Finset.prod_insert hi]
    exact h₁.mul h₂

end Langlands.Analysis.Meromorphic

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis.Meromorphic

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R)

/-- Evaluation on the chosen real split direction, with the scale
incorporated in that direction. -/
def wallEval (H : P.splitPart) : P.ComplexDual →L[ℂ] ℂ where
  toFun ν := ν H
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := P.continuous_complexDual_eval H

/-- The real dual direction normalized to pair to one with a nonzero `H`. -/
def wallDirection (H : P.splitPart) : P.ComplexDual :=
  ComplexDual.ofReal P ((P.splitTraceForm H H)⁻¹ • P.splitTraceForm H)

theorem wallEval_direction {H : P.splitPart} (hH : H ≠ 0) :
    P.wallEval H (P.wallDirection H) = 1 := by
  have h : 0 < P.splitTraceForm H H :=
    P.traceForm_self_pos_of_mem H.property (fun he => hH (Subtype.ext he))
  change ((↑((P.splitTraceForm H H)⁻¹ * P.splitTraceForm H H)) : ℂ) = 1
  rw [inv_mul_cancel₀ h.ne', Complex.ofReal_one]

theorem wallEval_surjective {H : P.splitPart} (hH : H ≠ 0) :
    Function.Surjective (P.wallEval H) := by
  intro z
  refine ⟨z • P.wallDirection H, ?_⟩
  rw [map_smul, P.wallEval_direction hH, smul_eq_mul, mul_one]

theorem wallEval_multiple (ν : P.ComplexDual) (H : P.splitPart) (r : ℝ) :
    P.wallEval (r • H) ν = r * P.wallEval H ν := by
  change ν (r • H) = r * ν H
  rw [map_smul, Complex.real_smul]

theorem wallEval_grade (ν : P.ComplexDual) (H : P.splitPart) (k : ℕ) :
    P.wallEval (k • H) ν = k * ν H := by
  change ν (k • H) = k * ν H
  rw [map_nsmul, nsmul_eq_mul]

theorem wallEval_neg (ν : P.ComplexDual) (H : P.splitPart) : P.wallEval (-H) ν = -(ν H) :=
  map_neg ν H

theorem wallEval_meromorphic {c : ℂ → ℂ} (hc : ∀ z, MeromorphicAt c z)
    {H : P.splitPart} (hH : H ≠ 0) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν : P.ComplexDual => c (ν H))
      {ν : P.ComplexDual | AnalyticAt ℂ c (ν H)} :=
  isMeromorphicOn_wall hc (P.wallEval H) (P.wallEval_surjective hH)

/-- The affine line through `t` with coordinate given by evaluation at `H`. -/
def wallLine (H : P.splitPart) (t : P.ComplexDual) (z : ℂ) : P.ComplexDual :=
  t + (z - t H) • P.wallDirection H

theorem wallLine_self (H : P.splitPart) (t : P.ComplexDual) : P.wallLine H t (t H) = t := by
  simp [wallLine]

theorem wallLine_rightInverse {H : P.splitPart} (hH : H ≠ 0) (t : P.ComplexDual) :
    Function.RightInverse (P.wallLine H t) (P.wallEval H) := by
  intro z
  rw [wallLine, map_add, map_smul, P.wallEval_direction hH, smul_eq_mul, mul_one]
  exact add_sub_cancel _ _

theorem wallLine_differentiable (H : P.splitPart) (t : P.ComplexDual) :
    Differentiable ℂ (P.wallLine H t) :=
  ((differentiable_id.sub_const (t H)).smul_const _).const_add _

theorem wallLine_imaginary (H : P.splitPart) {t : P.ComplexDual} (ht : ∀ X, (t X).re = 0)
    {z : ℂ} (hz : z.re = 0) (X : P.splitPart) : (P.wallLine H t z X).re = 0 := by
  change (t X + (z - t H) * (↑((P.splitTraceForm H H)⁻¹ * P.splitTraceForm H X) : ℂ)).re = 0
  simp [Complex.mul_re, ht, hz]

/-- A transversal can be chosen through the prescribed open set so
that no denominator of the exhaustion vanishes identically on it. -/
theorem exists_admissible_wallLine {V : P.ComplexDual → Type d}
    [∀ t, AddCommMonoid (V t)] [∀ t, Module ℂ (V t)] {D : ℕ → Set P.ComplexDual}
    (a : MeromorphicExhaustion V D) {H : P.splitPart} (hH : H ≠ 0)
    {U : Set P.ComplexDual} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U, Function.RightInverse (P.wallLine H t) (P.wallEval H) ∧
      a.AdmissibleMap (P.wallLine H t) ∧ ∀ n, a.den n t ≠ 0 := by
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  let : CompleteSpace P.ComplexDual := FiniteDimensional.complete ℂ _
  obtain ⟨t, ht, htU⟩ := a.dense_common.exists_mem_open ho hne
  have hden : ∀ n, a.den n t ≠ 0 := mem_iInter.mp ht
  refine ⟨t, htU, P.wallLine_rightInverse hH t, ⟨P.wallLine_differentiable H t, ?_⟩, hden⟩
  intro n h
  apply hden n
  simpa only [Function.comp_apply, wallLine_self, Pi.zero_apply] using congrFun h (t H)

end Langlands.RealReductive.ParabolicPair
