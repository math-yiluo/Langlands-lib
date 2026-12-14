import Langlands.BaseChange.Unitary.SimilitudeIntegralUpperLevel
import Langlands.BaseChange.Unitary.SimilitudeIntegralUnitTests

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Topology
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open Langlands.HarmonicAnalysis
open scoped CategoryTheory.MonObj
open Langlands.Shimura Langlands.RankinSelberg Filter
namespace Langlands.BaseChange.Unitary

private theorem unique_at_level {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] (K : OpenSubgroup X) (hc : IsCompact (K : Set X))
    (mu : Measure X) (h : mu.IsHaarMeasure) (S : Set X) (hs : mu S = 1)
    (he : ∀ x, x ∈ S ↔ x ∈ K) : normalizedCompactOpenHaar K hc = mu := by
  have hw : mu (compactOpenPositive K hc) = 1 := by
    change mu (K : Set X) = 1
    rwa [← (show S = (K : Set X) from Set.ext he)]
  have heq := Measure.haarMeasure_unique mu (compactOpenPositive K hc)
  rw [hw, one_smul] at heq
  exact heq.symm

private theorem indicator_comp {X Y : Type} (f : X → Y) (S : Set Y) (K : Set X)
    (he : ∀ x, f x ∈ S ↔ x ∈ K) : S.indicator (fun _ => (1 : ℂ)) ∘ f =
      K.indicator (fun _ => (1 : ℂ)) := by
  classical
  funext x
  simp only [Function.comp_apply, Set.indicator, he]

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) (v : Langlands.Global.FinitePlace k)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "Hv" => PlaceGroupPoints k H (Sum.inr v)
local notation "P" => placeCompletion k (Sum.inr v)
set_option quotPrecheck false in
local notation "θ" => GroupScheme.affinePointsTarget H (τ).asIso.hom P

private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : IsTopologicalGroup Hv := (H).affinePointsIsTopologicalGroup P
private local instance : LocallyCompactSpace Hv := (H).affinePointsLocallyCompactSpace P
private local instance : T2Space Hv := (H).affinePointsT2Space P
private local instance : SecondCountableTopology P := finiteCompletion_secondCountableTopology k v
private local instance : SecondCountableTopology Hv := (H).affinePointsSecondCountableTopology P
private local instance : SecondCountableTopology Gv := (G).affinePointsSecondCountableTopology P

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  SimilitudeIntegralDatum.completionCharZero SimilitudeIntegralDatum.integralPrime
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace
variable [NeZero n] {d : ℕ} (a : Module.Basis (Fin d) k L)
local notation "Xint" => similitudeIntegralVariables D.basis D.involution.involution v
local notation "Yint" => similitudeRestrictedIntegralVariables D.basis D.involution.involution a v

/-- An integral comparison using a specified adjoint chart at the given place. -/
structure SimilitudeIntegralComparison where
  datum : SimilitudeIntegralDatum D v
  model : UnramifiedSimilitudeDatum.{0,0,0,0,0,0} (FiniteCompletion k v) n
  charts : SimilitudeRealizationCharts datum.prescribed model
  base : ∀ x : model.base.G, (SimilitudeRealizationCharts.atChart datum.prescribed model charts
    datum.q datum.adj).localEquiv.base x ∈ Xint ↔ x ∈ model.base.K.subgroup
  upper : ∀ y : model.upper.G, (SimilitudeRealizationCharts.atChart datum.prescribed model charts
    datum.q datum.adj).localEquiv.upper y ∈ Yint ↔ y ∈ model.upper.K.subgroup

namespace SimilitudeIntegralComparison

theorem eventually_nonempty :
    ∀ᶠ u in cofinite, Nonempty (SimilitudeIntegralComparison D u a) := by
  filter_upwards [SimilitudeIntegralDatum.eventually_nonempty D,
    SimilitudeIntegralDatum.eventually_extensionOrder (D := D) a] with u hu ha
  obtain ⟨A⟩ := hu
  obtain ⟨W⟩ := ha
  exact ⟨⟨A, A.model, A.charts, A.base_level, A.upper_level a A.model A.charts W⟩⟩

variable {D v a} (U : SimilitudeIntegralComparison D v a)

/-- The comparison associated to the underlying charts. -/
def comparison : SimilitudeChartComparison U.datum.prescribed U.model :=
  SimilitudeRealizationCharts.atChart U.datum.prescribed U.model U.charts U.datum.q U.datum.adj

local notation "R" => U.comparison.localEquiv

theorem base_haar (mu : Measure Gv) (h : mu.IsHaarMeasure) (hs : mu Xint = 1) :
    Measure.map (R).base U.model.base.normalizedHaar = mu := by
  refine (R).baseHaar_preserving.map_eq.trans ?_
  apply unique_at_level _ _ mu h (Xint) hs
  intro x
  obtain ⟨z, rfl⟩ := (R).base.surjective x
  exact (U.base z).trans ((R).base_mem_level z).symm

theorem upper_haar (nu : Measure Hv) (h : nu.IsHaarMeasure) (hs : nu Yint = 1) :
    Measure.map (R).upper U.model.upper.normalizedHaar = nu := by
  refine (R).upperHaar_preserving.map_eq.trans ?_
  apply unique_at_level _ _ nu h (Yint) hs
  intro x
  obtain ⟨z, rfl⟩ := (R).upper.surjective x
  exact (U.upper z).trans ((R).upper_mem_level z).symm

theorem integral_sums (mu : Measure Gv) (nu : Measure Hv)
    (A : SimilitudeFiniteOrbitalData D v mu nu) (hm : mu Xint = 1) (hn : nu Yint = 1)
    (x : U.model.base.G) (hg : IsSimilitudeRegularAt iG v false ((R).base x))
    (hx : U.model.base.IsRegularSemisimple x)
    (r : SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate ((R).base x)))
    (s : SimilitudeFibreRepresentatives θ (IsSimilitudeStableNorm j τ l ((R).base x))) :
    (∑ i, A.m.value ((Xint).indicator (fun _ => (1 : ℂ))) (r.point i)) =
      ∑ i, A.m'.value ((Yint).indicator (fun _ => (1 : ℂ))) (s.point i) := by
  obtain ⟨ho, ht⟩ := A.transport _ hg
  exact U.comparison.unitSums x A.m A.m' r s hx (U.base_haar mu A.m.haar hm)
    (U.upper_haar nu A.m'.haar hn) ho ht _ _
    (indicator_comp (R).base (Xint) _ U.base) (indicator_comp (R).upper (Yint) _ U.upper)

variable (D a) in
/-- The cofinite unit tests follow once geometric regularity is detected
on the lower matrix model of an integral comparison. -/
theorem cofiniteUnits_of_regular
    (h : ∀ (u : Langlands.Global.FinitePlace k) (C : SimilitudeIntegralComparison D u a)
      (x : C.model.base.G), IsSimilitudeRegularAt iG u false (C.comparison.localEquiv.base x) →
        C.model.base.IsRegularSemisimple x) : Nonempty (SimilitudeCofiniteUnits D) := by
  apply nonempty_similitudeCofiniteUnits_of_integralSums D a
  filter_upwards [eventually_nonempty D a] with u hu
  obtain ⟨C⟩ := hu
  intro mu nu A hm hn g hg r s
  obtain ⟨x, rfl⟩ := C.comparison.localEquiv.base.surjective g
  exact C.integral_sums mu nu A hm hn x hg (h u C x hg) r s

end SimilitudeIntegralComparison
end Langlands.BaseChange.Unitary
