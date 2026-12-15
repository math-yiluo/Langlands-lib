import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameModel

/-! # Tame fixed lines on the support of central weights -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter NumberField IsDedekindDomain Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

section General
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)

/-- At this coordinate every admissible isotypic model of the summand has
nonzero fixed vectors under the compact open lifted level. -/
def HasKPLiftedSupport (hν : IsKPQuotientRightInvariant D σ ν) (X : Submodule ℂ (Lp ℂ 2 ν))
    (i : V) : Prop :=
  IsOpen (D.liftedLevel i : Set (L i)) ∧ IsCompact (D.liftedLevel i : Set (L i)) ∧
  ∀ {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (L i) U},
    IsAdmissible ρ → IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) X →
    fixedVectors ρ (D.liftedLevel i) ≠ ⊥

/-- Transfer the nonvanishing assertion to an isomorphic local group. -/
theorem HasKPLiftedSupport.transport {i : V} {X : Submodule ℂ (Lp ℂ 2 ν)}
    (h : HasKPLiftedSupport hν X i) {G : Type} [Group G] [TopologicalSpace G]
    (e : L i ≃ₜ* G) (j : G →* D.cocycle.Extension) (he : ∀ g, j g = D.localEmbedding i (e.symm g))
    (J : Subgroup G) (hj : ∀ g, e.symm g ∈ D.liftedLevel i ↔ g ∈ J)
    {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U}
    (ha : IsAdmissible ρ) (his : IsKPL2RightTranslationIsotypic ν hν ρ j X) :
    fixedVectors ρ J ≠ ⊥ := by
  have hn := h.2.2 (isAdmissible_comp_continuousMulEquiv ρ e ha)
    (his.comp_group e.toMonoidHom _ (fun x => (he (e x)).trans
      (congrArg (D.localEmbedding i) (e.symm_apply_apply x))))
  rw [fixedVectors_comp_mulEquiv ρ e.toMulEquiv (D.liftedLevel i)] at hn
  have heq : (D.liftedLevel i).comap e.symm.toMonoidHom = J := Subgroup.ext hj
  rw [← heq]
  exact hn

variable {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
  [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hr : r ≠ 0) (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)
variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}
variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf
    (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {w : C → ℂ}

include hr hOpen hπ hA hσ in
/-- Left invariance at the lifted level forces local support whenever the
original weight of this summand is nonzero. -/
theorem HasKPSectorWeights.liftedSupport (hw : HasKPSectorWeights hν C t dg F w)
    (j : C) (hne : w j ≠ 0) (i : V) (hm : HasKPTameModel hν j.val i)
    [T2Space (L i)] [LocallyCompactSpace (L i)] [SecondCountableTopology (L i)]
    [TotallyDisconnectedSpace (L i)] [MeasurableSpace (L i)] [BorelSpace (L i)]
    (μ : Measure (L i)) [μ.IsHaarMeasure]
    (hb : ∀ k ∈ D.liftedLevel i, ∀ x, F i (k * x) = F i x) :
    HasKPLiftedSupport hν j.val i := by
  refine ⟨hm.1,hm.2.1,?_⟩
  intro U g m ρ ha his he
  apply hne
  refine hw.zero_of_no_fixed hr hOpen hπ hA hσ j i μ ⟨D.liftedLevel i,hm.1⟩ hm.2.1 ha his
    (fun k => hb _ k.property) ?_
  change Module.finrank ℂ (fixedVectors ρ (D.liftedLevel i)) = 0
  rw [he]
  simp

end General

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (σ).Extension
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- In twisted coordinates the normalized tame splitting has a fixed line
on every genuine summand with lifted support. -/
theorem hasTameLine_of_liftedSupport (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
      HasKPLiftedSupport hν X (.inl v) → C.HasTameLine v hv hν X := by
  let := C.topology
  let D := C.tameSplit v hv
  let := D.topology
  intro ν hν hfin X hx hs
  obtain ⟨U,_,_,ρ,ha,hi,his,hd⟩ := C.exists_tameTraceModel v hv ν hν hfin X hx
  exact ⟨U,inferInstance,inferInstance,ρ,ha,hi,his,hd (hs.transport
    (C.traceLocalHomeomorph v D) j (C.traceLocalEquiv_embedding v) D.lift.range
    (C.traceLocalEquiv_level v hv) ha his)⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
