import Langlands.Covering.KazhdanPatterson.KPTraceChamber
import Langlands.Covering.KazhdanPatterson.KPTraceNormProjection
import Langlands.Global.AdelicNormOneSiegelMajorant

/-! # Norm-one Siegel estimates for KP trace smoothing -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors
local notation "H" => normOneSubgroup K S
local notation "Γ" => rationalNormOneSubgroup K S
local notation "Y" => NormOneRationalQuotient K S
local notation "p₁" => kpTraceNormProjection C.datum (Nat.succ_ne_zero r)

/-- Rapid decay in the logarithmic height after dividing by the square root
of the Siegel modulus, tested on norm-one projections. -/
def TraceSiegelDecay (f : Q → ℂ) : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ S)
    (nu : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of K)))
    (j : T₀ ⟶ T), IsSiegelAlgebraicSetup K S T i nu T₀ j →
  ∀ (L : CompactFactors K S (Standard.unipotentScheme i nu ∅) (Standard.leviScheme i nu ∅))
    (t : ℝ≥0ˣ) (Ω : Set (AdelicGroupPoints K S)), IsCompact Ω → ∀ d : ℕ,
  ∃ B : ℝ, 0 ≤ B ∧ ∀ a (x : E), IsSiegelPoint K S T i nu T₀ j L t Ω a (π x) → π x ∈ H →
    ‖f (q x)‖ * adelicLogHeight K S ρ (π x) ^ d ≤ B * Real.sqrt (siegelModulus K S T i nu T₀ j a)

private theorem trace_fibre (p : Q → Y) (hp : ∀ x, p (q x) = LeftCosetSpace.mk Γ (p₁ x))
    (z : Q) (x : H) (hz : p z = LeftCosetSpace.mk Γ x) :
    ∃ y : E, q y = z ∧ π y = x.val := by
  let := C.topology
  have := C.group
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  obtain ⟨y,hy,rfl⟩ := kpTrace_normOne_surjective C.datum C.levels C.proj C.rationalLift
    (Nat.succ_ne_zero r) hA z
  rw [hp,LeftCosetSpace.mk_eq_mk_iff] at hz
  let a := rationalNormOneSubgroupInclusion K S ⟨_,hz⟩
  have ham : σ a ∈ C.rationalLift.range := by
    rw [← range_kpCoverRationalLift C.datum C.rationalLift]
    exact ⟨a,rfl⟩
  refine ⟨σ a * y, LeftCosetSpace.mk_subgroup_mul Δ
    ⟨_, (le_sup_right : C.rationalLift.range ≤ Δ) ham⟩ y, ?_⟩
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  rw [map_mul, isRationalLift_kpCoverRationalLift C.datum C.rationalLift hσ a]
  change x.val * (p₁ y).val⁻¹ * π y = x.val
  rw [kpTraceNormProjection_val C.datum _ _ hy, inv_mul_cancel_right]

private theorem trace_fibre_decay (p : Q → Y) (hp : ∀ x, p (q x) = LeftCosetSpace.mk Γ (p₁ x))
    (f : Q → ℂ) (hf : C.TraceSiegelDecay f) : HasFibreSiegelDecay ρ p f := by
  intro T i nu T₀ j hset L t Ω hΩ d
  obtain ⟨B,hB,hf'⟩ := hf T i nu T₀ j hset L t Ω hΩ d
  refine ⟨B+1,by positivity,fun a x hx z hz => ?_⟩
  obtain ⟨y,rfl,hy⟩ := C.trace_fibre p hp z x hz
  have h := hf' a y (hy.symm ▸ hx) (hy.symm ▸ x.property)
  rw [hy] at h
  have h1 := one_le_adelicLogHeight ρ x.val
  have h2 := one_le_pow₀ h1 (n := d)
  rw [Real.sqrt_div' _ (zero_le_one.trans h2), ← mul_div_assoc,
    le_div_iff₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le h2))]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr h2)) (norm_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)))

theorem exists_traceSiegelMajorant :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q), IsKPQuotientRightInvariant C.datum C.rationalLift ν →
      ∀ [IsFiniteMeasure ν], ν ≠ 0 → ∃ g : Q → ℝ,
      (∀ x, 1 ≤ ‖g x‖) ∧ Continuous g ∧ Integrable (fun x => g x ^ 2) ν ∧
      ∀ f, C.TraceSiegelDecay f → ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖g x‖ := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin hne
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  obtain ⟨p,hp,he,b,_,hm⟩ := exists_kpTraceQuotientProjection C.datum C.levels C.proj C.rationalLift
    hσ (Nat.succ_ne_zero r) ν hne hν
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (S).X.left)
    infer_instance
  obtain ⟨g,hg,hi,h1,hg'⟩ := exists_fibreSiegelMajorant ρ
    (isConnectedReductive_generalLinear K (Fin (r+1))) hρ p
  let : BorelSpace Q := ⟨rfl⟩
  refine ⟨g ∘ p,fun x => (h1 _).trans (le_abs_self _),hg.comp hp,?_,fun f hf => ?_⟩
  · apply Integrable.comp_measurable (g := fun y => g y ^ 2) _ hp.measurable
    rw [hm]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  · obtain ⟨B,hB,hf'⟩ := hg' f (C.trace_fibre_decay p he f hf)
    exact ⟨B,fun x => (hf' x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hB.le)⟩

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- Logarithmic Siegel decay of the smooth representatives suffices for
fixed-label smoothing. -/
theorem traceLevelSmoothing_of_siegelDecay (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      (∀ N : ℕ, ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
        (z : Q → ℂ) =ᵐ[ν] f → C.TraceSiegelDecay f) →
      C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B d t hne hb
  obtain ⟨g,_,hg,hi,hf'⟩ := C.exists_traceSiegelMajorant ν hν hne
  apply C.traceLevelSmoothing_of_growth hr h1 V D m ν hν B d t hne
  apply C.traceLevelGrowth_of_smoothBounds hr h1 V D m hv ν hν B d t hne
  intro N
  refine ⟨fun _ => g, fun _ => ⟨hg,hi⟩,fun z hz f hf he => ⟨0,?_⟩⟩
  exact hf' f (hb N z hz f hf he)

variable {C}

/-- The same conclusion follows if only the chosen maximal constant terms
satisfy the logarithmic Siegel estimate. -/
theorem TraceChamber.smoothing_of_siegelDecay (A : C.TraceChamber) (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      (∀ N : ℕ, ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
        (z : Q → ℂ) =ᵐ[ν] f → C.TraceSiegelDecay (A.mainTerm f)) →
      C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B d t hne hb
  obtain ⟨g,hg1,hg,hi,hf'⟩ := C.exists_traceSiegelMajorant ν hν hne
  apply A.smoothing_of_mainTerm hr h1 V D m hv ν hν B d t hne
  intro N
  refine ⟨fun _ => g, fun _ => ⟨hg1,hg,hi⟩,fun z hz f hf he => ⟨0,?_⟩⟩
  exact hf' _ (hb N z hz f hf he)

end Langlands.KazhdanPatterson.KPTraceCoverData
