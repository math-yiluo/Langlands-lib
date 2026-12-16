import Langlands.Covering.KazhdanPatterson.KPCoverCellWeight
import Langlands.Covering.KazhdanPatterson.KPCuspidalCellLevel

/-! # Auxiliary cell pairs with a prescribed cuspidal parameter -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option quotPrecheck false
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.KPTraceCoverData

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
  (V : Finset (HeightOneSpectrum (𝓞 K)))
local notation "σ" => (fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)
local notation "G" => (fun v : V => ((σ) v).Extension)
local notation "A" => InfiniteAdelicGL K (r+1)
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
local notation "ε" => (fun v : V => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property)
open GeneralLinear.BlockShape Hecke.TestFunction BaseChange CompletionPadic
local notation "Fv" => (fun v : V => (HeightOneSpectrum.adicAbv K v.val).Completion)
local notation "I₀" => (fun v : V => (singletons (r+1)).leviCongruenceOpenSubgroup (Fv v))

variable (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
  [CompactSpace (AdeleQuotient K)]

open Automorphic Correspondence Unramified
local notation "M" => (fun v : V => GeneralLinear (r+1) (Fv v))
local notation "Ord" => (fun v : V => AutomorphicObject.{0,0} (padicField v.val) r.succPNat)
local notation "Obj" => (fun v : V => KPCellCompetitor (σ v) (D v) (ε v))

/-- The tuple gives both the parameter and an actual local component. The
two tests project on the indicated competitors and respect the cell levels. -/
def AuxiliaryCellPair (v : V) (D₀ : LocalSplitData (projection (σ v)))
    (R : CuspidalOperatorRealization K r) (a : Eigenvalues (r+1))
    (S : Set (Ord v)) (T : Set (KPCellCompetitor (σ v) D₀ (ε v)))
    (z : Fin (r+1) → ℂˣ) (f : SchwartzBruhat (M v))
    (ft : letI := D₀.topology; SchwartzBruhat (G v)) : Prop :=
  letI := D₀.topology
  letI : Fintype (rootsOfUnity n (Fv v)) := Fintype.ofFinite _
  Eigenvalues.ofTuple z = a ∧
  IsCuspidalRealizationLocalComponent R v.val
    ((kpCompletionPrincipalSeries v.val (e v.val) z).comp (Matrix.GeneralLinearGroup.map (e v.val).toRingHom)) ∧
  f ∈ biInvariant (I₀ v).toSubgroup (I₀ v).toSubgroup ∧
  ft ∈ biInvariant (D₀.liftSubgroup (I₀ v)) (D₀.liftSubgroup (I₀ v)) ∧
  IsKPFiniteCellProjection (padicField v.val) (e v.val) (kpLinearPadicContinuous v.val e he)
    (kpLinearPadicContinuous_symm v.val e he) (kpFinitePlace_natCast_ne_zero (n := n) v.val)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.val 0 C.hc C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val) c D₀ (ε v) z S T f ft

private theorem exists_pair (v : V) (D₀ : LocalSplitData (projection (σ v)))
    (R : CuspidalOperatorRealization K r) (a : Eigenvalues (r+1))
    (hv : (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hD : D₀ = C.tameSplit v.val hv) (ha : C.HasCuspidalCellProjection v.val hv e R a)
    (S : Set (Ord v)) (T : Set (KPCellCompetitor (σ v) D₀ (ε v))) (hS : S.Finite) (hT : T.Finite) :
    letI := D₀.topology
    ∃ z f ft, C.AuxiliaryCellPair V e he v D₀ R a S T z f ft := by
  subst D₀
  let := (C.tameSplit v.val hv).topology
  let : Fintype (rootsOfUnity n (Fv v)) := Fintype.ofFinite _
  obtain ⟨z, ϖ, hz, _, hR, he₁, he₂, h⟩ := ha
  obtain ⟨b, hb⟩ := h S T hS hT
  exact ⟨z, _, _, hz, hR, kpInterpolatedCellTest_mem ϖ b,
    kpInterpolatedCoverTest_mem (σ v) (C.tameSplit v.val hv) (ε v).val ϖ b, hb⟩

/-- Insert the pairs simultaneously on the auxiliary subset. At all other
places the supplied tests are unchanged. -/
theorem exists_auxiliaryCellPairs (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    {W : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e W)
    (U : Finset V) (hw : ∀ v ∈ U, v.val ∉ W)
    (hv : ∀ v ∈ U, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hD : ∀ v, ∀ h : v ∈ U, D v = C.tameSplit v.val (hv v h))
    (S : ∀ v, Set (Ord v)) (T : ∀ v, Set (Obj v))
    (hS : ∀ v ∈ U, (S v).Finite) (hT : ∀ v ∈ U, (T v).Finite) :
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    ∀ (f₀ : ∀ v, SchwartzBruhat (M v)) (ft₀ : ∀ v, SchwartzBruhat (G v)),
    ∃ (z : V → Fin (r+1) → ℂˣ) (f : ∀ v, SchwartzBruhat (M v)) (ft : ∀ v, SchwartzBruhat (G v)),
      (∀ v ∉ U, f v = f₀ v ∧ ft v = ft₀ v) ∧
      ∀ v, ∀ h : v ∈ U, C.AuxiliaryCellPair V e he v (D v) i.val.1
        (i.parameters ⟨v.val, hw v h⟩) (S v) (T v) (z v) (f v) (ft v) := by
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  intro f₀ ft₀
  have aux (v : V) : ∃ (z : Fin (r+1) → ℂˣ) (f : SchwartzBruhat (M v)) (ft : SchwartzBruhat (G v)),
      (v ∉ U → f = f₀ v ∧ ft = ft₀ v) ∧
      ∀ h : v ∈ U, C.AuxiliaryCellPair V e he v (D v) i.val.1
        (i.parameters ⟨v.val, hw v h⟩) (S v) (T v) z f ft := by
    by_cases h : v ∈ U
    · have hh := C.hasCuspidalCellProjection e (Nat.succ_lt_succ hr) h1 i
        ⟨v.val, hw v h⟩ (hv v h) (he v.val)
      obtain ⟨z, f, ft, hp⟩ := C.exists_pair V e he v (D v) i.val.1 _ (hv v h) (hD v h) hh
        (S v) (T v) (hS v h) (hT v h)
      exact ⟨z, f, ft, fun hn => (hn h).elim, fun _ => hp⟩
    · exact ⟨1, f₀ v, ft₀ v, fun _ => ⟨rfl, rfl⟩, fun h' => (h h').elim⟩
  choose z f ft ht hp using aux
  exact ⟨z, f, ft, ht, hp⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
