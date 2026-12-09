import Langlands.Covering.KazhdanPatterson.KPSectionCompactDerivativeTopology

/-! # Joint continuity of normalized flat point evaluation -/

noncomputable section
set_option autoImplicit false

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped Classical Pointwise Topology

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

universe u v
attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω : kpPowerCenterPreimage D c →* ℂˣ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "T" => ArchimedeanGL.EnvelopingAlgebra K r

local notation "V" => (Fin r → ℂ)
local notation "sectionLevel" L:arg => kpSectionsAtLevel (D := D) (c := c) (hOpen := hOpen)
  (hπ := hπ) (hA := hA) (hσ := hσ) (ω := ω) L
local notation "derivativeTopology" L:arg b:arg C:arg => kpSectionDerivativeTopology (D := D)
  (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) (ω := ω) L b C

private abbrev jointEvaluationStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

variable [Finite A] {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}
  (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hN hμ hω hl hχ hχinv hΛ in
/-- Evaluation at one group point, viewed as a linear map into the continuous
functions on a compact subset of the normalization strip. -/
def IsKPNormalizedIntertwiningFamily.flatEvaluationOnCompact (L : Set E)
    (Q : Compacts V) (hQ : (Q : Set V) ⊆ jointEvaluationStrip n l)
    (w : Equiv.Perm (Fin r)) (g : E) : (sectionLevel L) →ₗ[ℂ] C(Q, ℂ) := by
  let eval (ν : Q) := hN.flatValueEval hμ hω hl hχ hχinv hΛ w g (ν : V)
  refine { toFun := fun f => ⟨fun ν => eval ν f.val, ?_⟩
           map_add' := fun f f' => ContinuousMap.ext fun ν => (eval ν).map_add f.val f'.val
           map_smul' := fun z f => ContinuousMap.ext fun ν => (eval ν).map_smul z f.val }
  have he := (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w f.val.property
    (isFlatBorelFamily_flatBorelFamily P f.val.val) g).continuousOn.mono hQ
  exact he.domRestrict.congr fun ν =>
    (hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g (hQ ν.property) f.val).symm

include hN hμ hω hl hχ hχinv hΛ in
@[simp]
theorem IsKPNormalizedIntertwiningFamily.flatEvaluationOnCompact_apply
    (L : Set E) (Q : Compacts V) (hQ : (Q : Set V) ⊆ jointEvaluationStrip n l)
    (w : Equiv.Perm (Fin r)) (g : E) (f : sectionLevel L) (ν : Q) :
    hN.flatEvaluationOnCompact hμ hω hl hχ hχinv hΛ L Q hQ w g f ν =
      N w (flatBorelFamily P f.val.val (ν : V)) g :=
  hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g (hQ ν.property) f.val

include hN hμ hω hl hχ hχinv hΛ in
/-- Normalized evaluation is continuous in the compact derivative topology,
uniformly over each compact subset of the strip. -/
theorem IsKPNormalizedIntertwiningFamily.continuous_flatEvaluationOnCompact
    {ι : Type*} [Countable ι] (L : Set E) (b : ι → T) (C : CompactExhaustion E)
    (hspan : Submodule.span ℂ (range b) = ⊤) (hL : L ∈ 𝓝 (1 : E))
    (Q : Compacts V) (hQ : (Q : Set V) ⊆ jointEvaluationStrip n l)
    (w : Equiv.Perm (Fin r)) (g : E) :
    letI := derivativeTopology L b C
    Continuous (hN.flatEvaluationOnCompact hμ hω hl hχ hχinv hΛ L Q hQ w g) := by
  let := derivativeTopology L b C
  refine continuous_of_isKPBoundedSectionFamily L b C hspan hL _ fun s hs => ?_
  choose δ hδ B hB hbound using fun ν : Q =>
    norm_kpNormalizedFlatValue_le_of_boundedSectionFamily hN hμ hω hl hχ hχinv hΛ hs w g (hQ ν.property)
  obtain ⟨t, ht⟩ := Q.isCompact.elim_nhds_subcover'
    (fun ν hν => Metric.ball ν (δ ⟨ν, hν⟩)) (fun ν hν => Metric.ball_mem_nhds ν (hδ ⟨ν, hν⟩))
  refine ⟨∑ ν ∈ t, B ν, fun f => (ContinuousMap.norm_le _ (Finset.sum_nonneg fun ν _ => hB ν)).mpr ?_⟩
  intro ν
  obtain ⟨η, hη, hνη⟩ : ∃ η ∈ t, (ν : V) ∈ Metric.ball (η : V) (δ η) := by
    simpa only [mem_iUnion, Subtype.coe_eta, exists_prop] using ht ν.property
  rw [hN.flatEvaluationOnCompact_apply hμ hω hl hχ hχinv hΛ]
  exact (hbound η ν hνη (hQ ν.property) f).trans (Finset.single_le_sum (fun j _ => hB j) hη)

include hN hμ hω hl hχ hχinv hΛ in
/-- At each strip parameter, evaluation at a fixed group point is jointly
continuous in the parameter and a section of fixed level. -/
theorem IsKPNormalizedIntertwiningFamily.continuousAt_flatJointEvaluation
    {ι : Type*} [Countable ι] (L : Set E) (b : ι → T) (C : CompactExhaustion E)
    (hspan : Submodule.span ℂ (range b) = ⊤) (hL : L ∈ 𝓝 (1 : E))
    (w : Equiv.Perm (Fin r)) (g : E) (q : V × sectionLevel L) (hq : q.1 ∈ jointEvaluationStrip n l) :
    letI := derivativeTopology L b C
    ContinuousAt (fun z : V × sectionLevel L => N w (flatBorelFamily P z.2.val.val z.1) g) q := by
  let := derivativeTopology L b C
  obtain ⟨Q, hQc, hQ, hQU⟩ := exists_compact_subset (isOpen_strip n l) hq
  let KQ : Compacts V := ⟨Q, hQc⟩
  let eval := hN.flatEvaluationOnCompact hμ hω hl hχ hχinv hΛ L KQ hQU w g
  have heval : Continuous eval := hN.continuous_flatEvaluationOnCompact hμ hω hl hχ hχinv hΛ
    L b C hspan hL KQ hQU w g
  have hpair : Continuous (fun z : KQ × sectionLevel L => eval z.2 z.1) :=
    continuous_eval.comp ((heval.comp continuous_snd).prodMk continuous_fst)
  let G (z : V × sectionLevel L) := N w (flatBorelFamily P z.2.val.val z.1) g
  have hG : ContinuousOn G (Q ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift (z : Q ×ˢ (univ : Set (sectionLevel L))) : KQ × sectionLevel L :=
      (⟨z.val.1, z.property.1⟩, z.val.2)
    have hLift : Continuous lift := (continuous_subtype_val.fst.subtype_mk _).prodMk
      continuous_subtype_val.snd
    refine (hpair.comp hLift).congr fun z => ?_
    exact hN.flatEvaluationOnCompact_apply hμ hω hl hχ hχinv hΛ L KQ hQU w g z.val.2 (lift z).1
  have hn := prod_mem_nhds (mem_interior_iff_mem_nhds.mp hQ) (univ_mem (f := 𝓝 q.2))
  exact (hG q (mem_of_mem_nhds hn)).continuousAt hn

end Langlands.KazhdanPatterson
