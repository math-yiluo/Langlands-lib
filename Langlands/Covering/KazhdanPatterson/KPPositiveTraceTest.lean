import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace
import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Covering.KazhdanPatterson.KPDiscreteSquareWeight
import Langlands.Covering.KazhdanPatterson.KPGenuineLevelSquare

/-! # Detecting a genuine discrete summand by positive trace tests -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.HarmonicAnalysis
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.TraceFormula.IsotypicTrace
open Langlands.UnitaryOccurrence
open scoped Classical

attribute [local instance] trivialCoefficientAction


variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
  (ε : A →* ℂˣ)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
local notation "R" => kpL2RightOperator ν hν

variable (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
variable (jInf : InfiniteAdelicGL K r →* D.cocycle.Extension)
    (hcInf : ∀ x, Continuous fun a => kpL2RightAction ν hν (jInf a) x)

local notation "M" => kpLabelSpace hν ε B d t
local notation "Rₜ" => kpLabelAction hν ε B d t
local notation "τ" => MonoidHom.comp Rₜ jInf
local notation "hτ" => kpInfiniteRestriction_unitary hν jInf hcInf (M) (kpLabelSpace_invariant hν ε B d t)

variable [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
    (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure]
variable {G : Type} [Group G] {S : Type} [Fintype S] {Dv : S → Type} [∀ v, Group (Dv v)]
    (j : G →* D.cocycle.Extension) (ι : ∀ v, Dv v →* G) (U : Subgroup G)
    [∀ v, TopologicalSpace (Dv v)] [∀ v, IsTopologicalGroup (Dv v)]
    [∀ v, SecondCountableTopology (Dv v)] [∀ v, MeasurableSpace (Dv v)] [∀ v, BorelSpace (Dv v)]
    (μ : ∀ v, Measure (Dv v)) [∀ v, (μ v).IsHaarMeasure]
    (hc : ∀ v x, Continuous fun a => kpL2RightAction ν hν (j (ι v a)) x)
local notation "ρ" => MonoidHom.comp Rₜ j
local notation "hn" => (fun b => kpLabelAction_norm hν ε B d t (j b))
local notation "hl" => (fun v => kpLabelAction_continuous hν ε B d t (j := fun a => j (ι v a)) (hc v))
variable (hU : ∀ a ∈ U, ∀ v b, Commute a (ι v b)) (hcomm : ∀ a b, Commute (jInf a) (j b))
variable [∀ v, T2Space (Dv v)] [∀ v, LocallyCompactSpace (Dv v)]
    [∀ v, TotallyDisconnectedSpace (Dv v)]
variable [Fintype A] (κ : ∀ v, A →* Dv v)
    (hk : ∀ v a, j (ι v (κ v a)) = NormalizedTwoCocycle.Extension.inl D.cocycle a)
    (hd : ∀ v w, v ≠ w → ∀ a b, Commute (ι v a) (ι w b))

local notation "L₀" => ∀ v, {L : OpenSubgroup (Dv v) // IsCompact (L : Set (Dv v))}
local notation "T" => fun f g => kpLabelTestOperator hν ε B d t jInf hcInf m g j ι U μ hc f

include hU hcomm hk hd in
theorem exists_kpLabelTestOperator_pos
    (ht : ∀ f g, IsTraceClass ((T) f g))
    (X : Submodule ℂ H) (hX : X ∈ B) (hdis : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (he : d X = t) (x : H) (hx : x ∈ X) (hne : x ≠ 0) (hfix : ∀ a ∈ U, π (j a) x = x) :
    ∃ (L : L₀) (φ : SmoothCompactKernel K r),
      let W := (T) (kpAntiGenuineAverages μ κ ε L) (correlation m φ)
      0 < (kpDiscreteTraceWeight B W X).re ∧ ∀ Y, 0 ≤ (kpDiscreteTraceWeight B W Y).re := by
  have hg (v : S) (a : A) (z : M) : ρ (ι v (κ v a)) z = (ε a : ℂ) • z := by
    have hz : z.val ∈ kpGenuineL2 ν hν ε := by
      have hy := (kpLabelExtension_range hν ε B d t (1 : M →L[ℂ] M) z.val).2
      change ((M).orthogonalProjectionOnto z.val).val ∈ kpGenuineL2 ν hν ε at hy
      simpa using hy
    apply Subtype.ext
    change π (j (ι v (κ v a))) z.val = (ε a : ℂ) • z.val
    rw [hk]
    exact hz a
  have hM : X ≤ M := (le_sSup (s := {Y ∈ B |
    IsKPDiscreteAutomorphicRepresentation ν hν ε Y ∧ d Y = t}) ⟨hX, hdis, he⟩).trans
      (Submodule.le_topologicalClosure _)
  let y : M := ⟨x,hM hx⟩
  have hy : y ≠ 0 := fun heq => hne (congrArg Subtype.val heq)
  have hu : y ∈ fixedSpace ρ U := mem_fixedSpace.mpr fun a ha => Subtype.ext (hfix a ha)
  let l := Finset.toList (Finset.univ : Finset S)
  obtain ⟨L,φ,hφ⟩ := exists_kpGenuineLevel_nonzero μ κ ε ρ ι hn hl hg U m τ hτ l
    (Finset.nodup_toList _) y hy hu
  refine ⟨L,φ,?_⟩
  let f := kpAntiGenuineAverages μ κ ε L
  let P := kpLevelTestOperator ρ ι U μ hn hl f m τ hτ φ l
  have hsq : (T) f (correlation m φ) = kpLabelExtension hν ε B d t (star P * P) :=
    congrArg (kpLabelExtension hν ε B d t) (kpGenuineLevelSquare μ κ ε ρ ι hn hl hg
      (fun v w hv a b => (hd v w hv a b).map ρ) U m τ hτ
      (fun a ha v b => (hU a ha v b).map ρ) (fun a b => (hcomm a b).map Rₜ)
      L φ l (Finset.nodup_toList _))
  have htc := ht f (correlation m φ)
  rw [hsq] at htc
  change 0 < (kpDiscreteTraceWeight B ((T) f (correlation m φ)) X).re ∧
    ∀ Y, 0 ≤ (kpDiscreteTraceWeight B ((T) f (correlation m φ)) Y).re
  rw [hsq]
  exact ⟨kpDiscreteSquareWeight_pos B (M) P X hX hdis.2.1 htc y hx hφ,
    kpDiscreteSquareWeight_nonneg B (M) P⟩

end Langlands.KazhdanPatterson
namespace Langlands.KazhdanPatterson.KPTraceCoverData

private theorem transport_covariance {A B G : Type} [Group A] [Group B] [Group G]
    (k : B →* G) (a : A ≃* B) (ε : A →* ℂˣ) (f : G → ℂ)
    (h : Langlands.HarmonicAnalysis.Distribution.IsAntiGenuine (k.comp a.toMonoidHom) ε f) :
    Langlands.HarmonicAnalysis.Distribution.IsAntiGenuine k (ε.comp a.symm.toMonoidHom) f := by
  intro b y
  have hb := h (a.symm b) y
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hb
  exact hb

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))

local notation "U" => kpOutsideLevel C.datum.liftedLevel (Set.range (selected V))
local notation "ι" => (fun v : V => C.traceFiniteInclusion v.val)
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "A" => InfiniteAdelicGL K (r+1)
local notation "j" => C.traceFiniteMap
local notation "jInf" => C.traceInfiniteMap hr h1
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "e" => C.ε.val

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]
open NormalizedTwoCocycle.Extension (inl)
open Langlands.HarmonicAnalysis.Distribution

/-- Global coefficients acting at one selected place in the twisted model. -/
def traceLocalCoefficient (v : V) : rootsOfUnity n K →* G v :=
  (inl (σ v)).comp (kpFinitePlaceCoefficientEquiv hζ v.val).toMonoidHom

omit [MeasurableSpace A] [BorelSpace A] in
theorem traceLocalCoefficient_map (v : V) (a : rootsOfUnity n K) :
    j (ι v (C.traceLocalCoefficient V v a)) = inl C.datum.cocycle a := by
  let b := kpFinitePlaceCoefficientEquiv hζ v.val a
  have he : kpFinitePlaceTwistedCoverEquiv hζ v.val c C.hc C.ρ (inl _ b) = inl _ b := by
    apply NormalizedTwoCocycle.Extension.ext
    · exact mul_one b
    · rfl
  change j (ι v (inl _ b)) = _
  rw [traceFiniteMap_inclusion, kpFinitePlaceTwistedAdelicEmbedding, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, he, WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding_inl]
  exact congrArg (inl C.datum.cocycle) ((kpFinitePlaceCoefficientEquiv hζ v.val).symm_apply_apply a)

/-- Any genuine discrete summand with an outside-fixed vector can be detected
with nonnegative real trace weights throughout the discrete decomposition. -/
theorem exists_traceTest_pos :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (X : Submodule ℂ (Lp ℂ 2 ν)), X ∈ B → IsKPDiscreteAutomorphicRepresentation ν hν e X →
      d X = t → C.traceLevelSmoothing hr h1 V D m ν hν B d t →
      (∃ x ∈ X, x ≠ 0 ∧ ∀ a ∈ U, kpL2RightAction ν hν (j a) x = x) →
    ∃ (f : ∀ v, SchwartzBruhat (G v)) (g : SmoothCompactKernel K (r+1)),
      (∀ v, IsAntiGenuine (inl (σ v))
        (kpFinitePlaceCoefficientCharacter hζ v.val e C.ε.property).val (f v)) ∧
      let T := C.traceTest hr h1 V D m ν hν B d t μ f g
      0 < (kpDiscreteTraceWeight B T X).re ∧ ∀ Y, 0 ≤ (kpDiscreteTraceWeight B T Y).re := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.val).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
    exact (D v).totallyDisconnectedSpace
  let := Fintype.ofFinite (rootsOfUnity n K)
  intro ν hν hfin B d t μ hμ X hX hdis he hs hx
  obtain ⟨x,hx,hne,hfix⟩ := hx
  obtain ⟨L,φ,hφ⟩ := exists_kpLabelTestOperator_pos hν e B d t jInf
    (C.continuous_infinite_orbit hr h1 ν hν hfin) m j ι U μ
    (C.continuous_finite_orbit V D ν hν hfin) (C.outside_commute V)
    (C.infinite_finite_commute hr h1) (C.traceLocalCoefficient V) (C.traceLocalCoefficient_map V)
    (fun v _ hv => C.traceFiniteInclusion_commute v.val (fun he => hv (Subtype.ext he)))
    (fun f g => C.traceTest_traceClass hr h1 V D m ν hν B d t μ f g hs)
    X hX hdis he x hx hne hfix
  refine ⟨kpAntiGenuineAverages μ (C.traceLocalCoefficient V) e L, correlation m φ, ?_, hφ⟩
  intro v
  exact transport_covariance (inl (σ v)) (kpFinitePlaceCoefficientEquiv hζ v.val) e
    (kpAntiGenuineCompactTest (μ v) (C.traceLocalCoefficient V v) e (L v))
    (kpAntiGenuineCompactTest_covariant (μ v) (C.traceLocalCoefficient V v) e (L v))

end Langlands.KazhdanPatterson.KPTraceCoverData
