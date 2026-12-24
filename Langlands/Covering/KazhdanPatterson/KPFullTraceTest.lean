import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionProof

/-! # Realizing labelled covering tests by a common operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open private transport_fixed transport_finite transport_product from
  Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionProof

section FullTest
open _root_.MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.HarmonicAnalysis
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.TraceFormula.IsotypicTrace
open Langlands.UnitaryOccurrence
open scoped _root_.InnerProductSpace Classical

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
local notation "R" => kpL2RightOperator ν hν

variable (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
variable (jInf : InfiniteAdelicGL K r →* D.cocycle.Extension)
    (hcInf : ∀ x, Continuous fun a => kpL2RightAction ν hν (jInf a) x)
include hcInf in
theorem kpFullInfinite_unitary : IsUnitaryRepresentation ((R).comp jInf) := by
  refine ⟨Langlands.TraceFormula.MultiPlace.continuous_unitaryAction _ ?_ hcInf, ?_⟩
  · exact fun a x => (kpL2RightTranslate ν hν (jInf a)).norm_map x
  · exact fun a x y => (kpL2RightTranslate ν hν (jInf a)).inner_map_map x y

local notation "M" => kpLabelSpace hν ε B d t
local notation "Rₜ" => kpLabelAction hν ε B d t
local notation "τ" => MonoidHom.comp Rₜ jInf
local notation "hτ" => kpInfiniteRestriction_unitary hν jInf hcInf (M) (kpLabelSpace_invariant hν ε B d t)

variable [MeasurableSpace (InfiniteAdelicGL K r)] [BorelSpace (InfiniteAdelicGL K r)]
    (m : Measure (InfiniteAdelicGL K r)) [m.IsHaarMeasure] (g : SmoothCompactKernel K r)

variable {G : Type} [Group G] {S : Type} [Fintype S] {Dv : S → Type} [∀ v, Group (Dv v)]
    (j : G →* D.cocycle.Extension) (ι : ∀ v, Dv v →* G) (U : Subgroup G)
    [∀ v, TopologicalSpace (Dv v)]
    [∀ v, SecondCountableTopology (Dv v)] [∀ v, MeasurableSpace (Dv v)] [∀ v, BorelSpace (Dv v)]
    (μ : ∀ v, Measure (Dv v)) [∀ v, (μ v).IsHaarMeasure]
    (hc : ∀ v x, Continuous fun a => kpL2RightAction ν hν (j (ι v a)) x)
    (f : ∀ v, SchwartzBruhat (Dv v))

local notation "ρ" => MonoidHom.comp Rₜ j
local notation "hn" => (fun b => kpLabelAction_norm hν ε B d t (j b))
local notation "hl" => (fun v => kpLabelAction_continuous hν ε B d t (j := fun a => j (ι v a)) (hc v))
local notation "ρ₀" => MonoidHom.comp R j
local notation "τ₀" => MonoidHom.comp R jInf
local notation "hτ₀" => kpFullInfinite_unitary hν jInf hcInf
local notation "hn₀" => (fun a x => (kpL2RightTranslate ν hν (j a)).norm_map x)

/-- The outside projection and integrated infinite and finite tests acting on the full quotient. -/
def kpFullTestOperator : H →L[ℂ] H :=
  kpLevelTestOperator ρ₀ ι U μ hn₀ hc f m τ₀ hτ₀ g (Finset.univ : Finset S).toList

/-- Transporting each of the three factors across the label inclusion puts
all the label dependence in a single orthogonal projection on the input. -/
theorem kpLabelTestOperator.eq_full :
    kpLabelTestOperator hν ε B d t jInf hcInf m g j ι U μ hc f =
      kpFullTestOperator hν jInf hcInf m g j ι U μ hc f ∘L (M).starProjection := by
  let J := (M).subtypeL
  have hJ (a : G) (x : M) : J (ρ a x) = ρ₀ a (J x) := rfl
  have hp := transport_fixed ρ ρ₀ J hJ U
    (fun a => kpLabelAction_inner hν ε B d t (j a))
    (fun a x y => (kpL2RightTranslate ν hν (j a)).inner_map_map x y)
  let l := (Finset.univ : Finset S).toList
  have hf := transport_finite ρ ρ₀ J hJ ι μ hn hl hn₀ hc f l
  have ha (x : M) : J (integratedKernel m τ hτ g x) = integratedKernel m τ₀ hτ₀ g (J x) :=
    DFunLike.congr_fun (kpIntegratedKernel_intertwine m τ hτ g τ₀ hτ₀ J (fun _ _ => rfl)) x
  exact transport_product J (kpFiniteTests ρ ι μ hn hl f l) (integratedKernel m τ hτ g)
    (fixedSpace ρ U).starProjection (kpFiniteTests ρ₀ ι μ hn₀ hc f l)
    (integratedKernel m τ₀ hτ₀ g) (fixedSpace ρ₀ U).starProjection hf ha hp (M).orthogonalProjectionOnto

end FullTest

namespace KPTraceCoverData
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
local notation "j" => C.traceFiniteMap
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "e" => C.ε.val
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- Full quotient test before imposing any spectral selection. -/
def fullTraceTest :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (_f : ∀ v, SchwartzBruhat (G v)) (_g : SmoothCompactKernel K (r+1)), Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  intro ν hν hfin μ hμ f g
  exact kpFullTestOperator hν (C.traceInfiniteMap hr h1) (C.continuous_infinite_orbit hr h1 ν hν hfin) m g j ι U μ
    (C.continuous_finite_orbit V D ν hν hfin) f

/-- The label test is the restriction of the full test, extended by zero. -/
theorem traceTest_eq_full :
    letI := C.topology
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (f : ∀ v, SchwartzBruhat (G v)) (g : SmoothCompactKernel K (r+1)),
    C.traceTest hr h1 V D m ν hν B d t μ f g =
      C.fullTraceTest hr h1 V D m ν hν μ f g ∘L (kpLabelSpace hν e B d t).starProjection := by
  let := C.topology
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G v) := fun v => localSplit_secondCountableTopology (σ v) (D v)
  intro ν hν hfin B d t μ hμ f g
  exact kpLabelTestOperator.eq_full hν e B d t (C.traceInfiniteMap hr h1) (C.continuous_infinite_orbit hr h1 ν hν hfin) m g j ι U μ
    (C.continuous_finite_orbit V D ν hν hfin) f

end KPTraceCoverData
end Langlands.KazhdanPatterson
