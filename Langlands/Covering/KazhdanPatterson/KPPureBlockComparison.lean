import Langlands.Covering.KazhdanPatterson.KPArchTensorCorrelation
import Langlands.Covering.KazhdanPatterson.KPGenuineBlockSystem

/-! # Induction on genuine discrete blocks using pure archimedean tests -/
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 360000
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

private local instance : MeasurableSpace (InfiniteAdelicGL K r) :=
  ArchimedeanGL.borelMeasurableSpace K r
private local instance : BorelSpace (InfiniteAdelicGL K r) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K r
variable (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure]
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
private theorem exists_kpLabelTestOperator_pure_pos
    (ht : ∀ f g, IsTraceClass ((T) f g))
    (X : Submodule ℂ H) (hX : X ∈ B) (hdis : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (he : d X = t) (x : H) (hx : x ∈ X) (hne : x ≠ 0) (hfix : ∀ a ∈ U, π (j a) x = x) :
    ∃ (L : L₀) (φ : SmoothCompactKernel K r), KPArchPureKernel φ ∧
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
  obtain ⟨L,ψ,hψ⟩ := exists_kpGenuineLevel_nonzero μ κ ε ρ ι hn hl hg U m τ hτ l
    (Finset.nodup_toList _) y hy hu
  let f := kpAntiGenuineAverages μ κ ε L
  let Q := kpFiniteTests ρ ι μ hn hl f l
  let W := integratedKernel m τ hτ
  have hact (u : SmoothCompactKernel K r) :
      kpLevelTestOperator ρ ι U μ hn hl f m τ hτ u l y = W u (Q y) := by
    have hq : Commute (W u) Q := kpFiniteTests_commute ρ ι μ hn hl f _
      (fun v b => kpIntegratedKernel_commute m τ hτ u ρ
        (fun a b => (hcomm a b).map Rₜ) (ι v b)) l
    change Q (W u ((fixedSpace ρ U).starProjection y)) = _
    rw [Submodule.starProjection_eq_self_iff.mpr hu]
    exact DFunLike.congr_fun hq.eq.symm y
  have hQ : Q y ≠ 0 := by
    intro hz
    apply hψ
    exact (hact ψ).trans (by rw [hz, map_zero])
  obtain ⟨φ,hpure,hφ⟩ := exists_kpArchPureKernel_ne_zero m hτ
    (integratedKernel_isIntegratedOperator m τ hτ) hQ
  refine ⟨L,φ,hpure,?_⟩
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
  exact ⟨kpDiscreteSquareWeight_pos B (M) P X hX hdis.2.1 htc y hx (fun heq => hφ ((hact φ).symm.trans heq)),
    kpDiscreteSquareWeight_nonneg B (M) P⟩

end Langlands.KazhdanPatterson
namespace Langlands.KazhdanPatterson.KPTraceCoverData

private theorem tensor_covariance {A B G : Type} [Group A] [Group B] [Group G]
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

private local instance : MeasurableSpace (InfiniteAdelicGL K (r+1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace (InfiniteAdelicGL K (r+1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)
variable (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]
open NormalizedTwoCocycle.Extension (inl)
open Langlands.HarmonicAnalysis.Distribution

/-- Any genuine discrete summand with an outside-fixed vector can be detected
with nonnegative real trace weights throughout the discrete decomposition. -/
theorem exists_pureTraceTest_pos :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (X : Submodule ℂ (Lp ℂ 2 ν)), X ∈ B → IsKPDiscreteAutomorphicRepresentation ν hν e X →
      d X = t → C.traceLevelSmoothing hr h1 V D m ν hν B d t →
      (∃ x ∈ X, x ≠ 0 ∧ ∀ a ∈ U, kpL2RightAction ν hν (j a) x = x) →
    ∃ (f : ∀ v, SchwartzBruhat (G v)) (g : SmoothCompactKernel K (r+1)), KPArchPureKernel g ∧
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
  obtain ⟨L,φ,hpure,hφ⟩ := exists_kpLabelTestOperator_pure_pos hν e B d t jInf
    (C.continuous_infinite_orbit hr h1 ν hν hfin) m j ι U μ
    (C.continuous_finite_orbit V D ν hν hfin) (C.outside_commute V)
    (C.infinite_finite_commute hr h1) (C.traceLocalCoefficient V) (C.traceLocalCoefficient_map V)
    (fun v _ hv => C.traceFiniteInclusion_commute v.val (fun he => hv (Subtype.ext he)))
    (fun f g => C.traceTest_traceClass hr h1 V D m ν hν B d t μ f g hs)
    X hX hdis he x hx hne hfix
  refine ⟨kpAntiGenuineAverages μ (C.traceLocalCoefficient V) e L, correlation m φ,
    hpure.correlation m, ?_, hφ⟩
  intro v
  exact tensor_covariance (inl (σ v)) (kpFinitePlaceCoefficientEquiv hζ v.val) e
    (kpAntiGenuineCompactTest (μ v) (C.traceLocalCoefficient V v) e (L v))
    (kpAntiGenuineCompactTest_covariant (μ v) (C.traceLocalCoefficient V v) e (L v))

end Langlands.KazhdanPatterson.KPTraceCoverData

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
open Langlands.Automorphic Langlands.TraceFormula Filter
open GeneralLinear.Iwasawa (IsUniformizingElement)

open Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open Langlands.HarmonicAnalysis
open scoped Classical
variable [CompactSpace (AdeleQuotient K)]
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation GeneralLinearLocalChart
open NormalizedTwoCocycle.Extension (inl)
open Langlands.HarmonicAnalysis.Distribution (IsAntiGenuine)
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open Langlands.BaseChange KPSphericalCuspidalFamily NumberField IsDedekindDomain
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

namespace KPTraceCoverData

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop)


/-- At a fixed exceptional set, require comparison only on pure products at infinity. -/
def HasPureTameComparison (V : Finset (Global.FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ) :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      Set (Submodule ℂ (Lp ℂ 2 ν)) → Prop := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B
  let σ := fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
  let G := fun v : V => (σ v).Extension
  exact ∃ D : ∀ v, LocalSplitData (projection (σ v)),
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∃ (μ : ∀ v, Measure (G v)) (_hμ : ∀ v, (μ v).IsHaarMeasure) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ),
    C.TraceCentralLabels ν hν B δ ∧ ∀ (t : ℝ) (ft : ∀ v, SchwartzBruhat (G v)),
      (∀ v, IsAntiGenuine (inl (σ v))
        (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val (ft v)) →
      ∀ g : SmoothCompactKernel K (r+1), KPArchPureKernel g →
      let T := C.traceTest hr h1 V D (leftHaarMeasure K (r+1)) ν hν B δ t μ ft g
      ∃ (g' : SmoothCompactKernel K (r+1))
        (f : ∀ v : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
          (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))
        (d : KPLinearIndex K r → ℝ) (t' : ℝ) (a : ℂ),
        KPBlockWordExpansion R V r (fun l => a * kpLinearRestrictedWordTrace V g' f d t' l -
          operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L T))

end KPTraceCoverData

/-- A comparison for the fixed cover degree and cocycle parameter in all
ranks above one on pure archimedean tensors. Its corrections may involve genuine discrete blocks. -/
def KPPureBlockComparison (hζ : (primitiveRoots n K).Nonempty) (c : ℤ) : Prop :=
  ∀ (r : ℕ) (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (C : KPTraceCoverData hζ (r+1) c),
  letI := C.topology
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 →
    ∀ [IsFiniteMeasure ν] (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    (∀ X ∈ B, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) →
    B.Pairwise (fun X Y => X ⟂ Y) → (sSup B).topologicalClosure = discretePart (kpL2RightAction ν hν) →
    ∃ V₀ : Finset (Global.FinitePlace K), ∀ V : Finset (Global.FinitePlace K), V₀ ⊆ V →
    ∀ (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
      (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
      (∀ w : {v // v ∉ V}, IsUniformizingElement
        (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
      C.HasPureTameComparison hr h1 (KPGenuineBlockSystem hζ c) V hv ϖ hν B

private theorem KPPureBlockComparison.step (h : KPPureBlockComparison hζ c) (hr : 0 < r)
    (ih : ∀ s < r, ∀ U p, KPGenuineBlockSystem hζ c s U p →
      ∃ D, KPHasIsobaricParameters (V := U) D p)
    {U : Finset (Global.FinitePlace K)} {p : {v // v ∉ U} → Eigenvalues (r+1)}
    (hp : KPGenuineBlockSystem hζ c r U p) : ∃ D, KPHasIsobaricParameters (V := U) D p := by
  obtain ⟨h1,C,ν,hν,hfin,X,hne,hX,V,hv,ϖ,hϖ,he⟩ := hp
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  obtain ⟨B,hXB,hB,ho,hd⟩ := exists_orthogonal_irreducible_family_mem (kpL2RightAction ν hν)
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x) hX.2
  obtain ⟨V₀,hV₀⟩ := h r hr h1 C ν hν hne B hB ho hd
  obtain ⟨W,hW⟩ := C.eventually_outsideFixed hν hX
  let Z := W ∪ (V₀ ∪ V)
  have hZ : V ⊆ Z := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  have hZ₀ : V₀ ⊆ Z := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  let j : {v // v ∉ Z} → {v // v ∉ V} := fun w => ⟨w.val, fun hw => w.property (hZ hw)⟩
  let hz := fun w => hv (j w)
  let ϖ' := fun w => ϖ (j w)
  obtain ⟨D,μ,hμ,δ,hδ,ht⟩ := hV₀ Z hZ₀ hz ϖ' (fun w => hϖ (j w))
  let G := fun v : Z => (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  let m := leftHaarMeasure K (r+1)
  have hs := C.traceLevelSmoothing_of_centralLabels hr h1 Z D m hz ν hν B δ hne hδ (δ X)
  obtain ⟨f,g,hg,ha,hpos,hnn⟩ := C.exists_pureTraceTest_pos hr h1 Z D m ν hν B δ (δ X) μ X hXB
    hX rfl hs (hW Z Finset.subset_union_left)
  obtain ⟨g',f',d,t,a,hc⟩ := ht (δ X) f ha g hg
  have hT := C.traceTest_traceClass hr h1 Z D m ν hν B δ (δ X) μ f g hs
  obtain ⟨hd', hg', hf⟩ := C.traceTest_range hr h1 Z D m hz ν hν B δ (δ X) μ f g
  let σ := fun w : {v // v ∉ Z} => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
  let H := fun w => (σ w).Extension
  let S := fun w : {v // v ∉ Z} => C.tameSplit w.val (hz w)
  let : ∀ w, TopologicalSpace (H w) := fun w => (S w).topology
  have : ∀ w, IsTopologicalGroup (H w) := fun w => (S w).isTopologicalGroup
  have : ∀ w, T2Space (H w) := fun w => (S w).t2Space
  have : ∀ w, LocallyCompactSpace (H w) := fun w => (S w).locallyCompactSpace
  have : ∀ w, SecondCountableTopology (H w) := fun w => localSplit_secondCountableTopology (σ w) (S w)
  let : ∀ w, MeasurableSpace (H w) := fun _ => borel _
  have : ∀ w, BorelSpace (H w) := fun _ => ⟨rfl⟩
  let μ₀ : ∀ w, Measure (H w) := fun _ => Measure.haar
  obtain ⟨hb, hw⟩ := C.tameWordTrace Z hz hν μ₀ ϖ' hB ho hd hT hd' hg' hf
  obtain ⟨A,hA⟩ := kpDetectIsobaricParameter
    (kpIsobaricWordExpansion_of_proper Z g' f' d t a (hc.of_lower ih))
    (kpDiscreteTraceWeight B (C.traceTest hr h1 Z D m ν hν B δ (δ X) μ f g))
    (C.tameSystem Z hz ϖ' hν) (fun w i => ⟨_,fun Y hY => hb Y hY w i⟩) hw X hpos (fun Y _ => hnn Y)
  refine ⟨A,hA.of_eventually ?_⟩
  filter_upwards [he] with v hv' hu hw'
  exact hv' hu (fun h' => hw' (hZ h'))

/-- Pure archimedean tests suffice for the genuine block induction. -/
theorem KPPureBlockComparison.induction (h : KPPureBlockComparison hζ c) :
    KPBlockTraceInduction (KPGenuineBlockSystem hζ c) := by
  suffices hi : ∀ r U p, KPGenuineBlockSystem hζ c r U p →
      ∃ D, KPHasIsobaricParameters (V := U) D p from fun r U p hp => Or.inl (hi r U p hp)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro U p hp
    cases r with
    | zero =>
      obtain ⟨_,C,ν,hν,hfin,X,_,hX,V,hv,ϖ,hϖ,he⟩ := hp
      let := C.topology
      exact C.rankOneTameSystem_isobaric V hv ϖ hϖ hν hX U p he
    | succ r => exact h.step (Nat.succ_pos r) ih hp

end Langlands.KazhdanPatterson
