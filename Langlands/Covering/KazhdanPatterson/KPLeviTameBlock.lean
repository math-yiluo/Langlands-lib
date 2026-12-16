import Langlands.Covering.KazhdanPatterson.KPLeviEulerProduct
import Langlands.Covering.KazhdanPatterson.KPTamePairExpansionProof
import Langlands.Covering.KazhdanPatterson.KPTameSeriesPair
import Langlands.Covering.KazhdanPatterson.KPGenuineBlockSystem

/-! # Spherical Levi lines of global discrete summands -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)
open CompletionPadic PadicField.TopologicalData Filter
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- Local data for evaluating a spherical block in a Levi product. -/
structure TameLeviLine where
  space : Type
  [add : AddCommGroup space]
  [module : Module ℂ space]
  τ : Representation ℂ G space
  ha : letI := (D).topology; IsAdmissible τ
  hi : τ.IsIrreducible
  hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1
  x : fixedVectors τ (D).lift.range
  hne : x.val ≠ 0
  χ : Subgroup.center G →* ℂˣ
  hχ : ∀ a : Subgroup.center G, ∀ y, τ a.val y = (χ a : ℂ) • y
  hε : ∀ a, χ ⟨inl σ a, (σ).inl_mem_center a⟩ = (εv).val a
  hu : ∀ a : Subgroup.center G, a.val ∈ (D).lift.range → χ a = 1

attribute [instance] TameLeviLine.add TameLeviLine.module

/-- The line belongs to the local isotypic representation of the global
summand, and the latter contains a nonzero integral fixed vector. -/
def IsTameLeviLine :
    letI := C.topology
    ∀ {ν : Measure Q}, IsKPQuotientRightInvariant C.datum C.rationalLift ν →
      Submodule ℂ (Lp ℂ 2 ν) → C.TameLeviLine v hv → Prop := by
  let := C.topology
  intro ν hν X A
  exact C.tameFixed v hv hν X ∧ IsKPL2RightTranslationIsotypic ν hν A.τ j X

/-- At every tame place with a nonzero fixed vector we can choose the
line, its irreducible model and its full central character. -/
theorem exists_tameLeviLine :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
      C.tameFixed v hv hν X → ∃ A, C.IsTameLeviLine v hv hν X A := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  intro ν hν hfin X hX hx
  have hc := C.continuous_twisted_orbit v D ν hν hfin
  obtain ⟨W, _, _, τ, ha, hi, his, hline⟩ := C.exists_tameTraceModel v hv ν hν hfin X hX
  have hnz := IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc U hU X τ his hx ha.1
  obtain ⟨x,hx',hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnz
  obtain ⟨ω, ⟨_,hω⟩, _⟩ := admissibleSchur_centralCharacter τ ha hi
  have hg := (kpTraceIsotypic C v hX τ his hi).2
  have he (a) : ω ⟨inl σ a, (σ).inl_mem_center a⟩ = (εv).val a :=
    Units.ext (smul_left_injective ℂ hx0 ((hω _ x).symm.trans (hg a x)))
  have hu (z : Subgroup.center G) (hz : z.val ∈ (D).lift.range) : ω z = 1 :=
    Units.ext (smul_left_injective ℂ hx0 ((hω z x).symm.trans
      ((show τ z.val x = x from hx' ⟨_, hz⟩).trans (one_smul ℂ x).symm)))
  exact ⟨⟨W,τ,ha,hi,hline hnz,⟨x,hx'⟩,hx0,ω,hω,he,hu⟩,hx,his⟩

/-- One can choose the local lines outside a finite set of places. -/
theorem eventually_tameLeviLine :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
      ∀ᶠ v : Global.FinitePlace K in cofinite,
        ∃ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
          (A : C.TameLeviLine v hv), C.IsTameLeviLine v hv hν X A := by
  let := C.topology
  intro ν hν hfin X hX
  filter_upwards [C.eventually_tameFixed hν X hX] with v hv
  obtain ⟨ht,hx⟩ := hv
  exact ⟨ht,C.exists_tameLeviLine v ht hν hX hx⟩

variable {C v hv}

/-- The spherical model for this central character at a chosen uniformizer. -/
def TameLeviLine.model (A : C.TameLeviLine v hv)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ) :
    CoverSphericalModel (ValuativeRel.valuation Fv) r G (Subgroup.center G) :=
  kpCoverSphericalModel (C.tameSplit_normalized v hv) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (tameDiagonal C v) hϖ εv A.χ A.hε A.hu

/-- Evaluation on the chosen spherical vector. -/
def TameLeviLine.coefficient (A : C.TameLeviLine v hv) (L : Module.Dual ℂ A.space) (g : G) : ℂ :=
  L (A.τ g A.x)

/-- The comparison with a lattice function holds for every normalized
functional on a local line, with the parameter of the global summand. -/
theorem TameLeviLine.hasKPLeviBlockCoefficient (A : C.TameLeviLine v hv)
    (e : FiniteCompletion K v ≃+* Fv) (he : Continuous e ∧ Continuous e.symm)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (hgen : HasKPStandardGenerators Fv r ϖ) (L : Module.Dual ℂ A.space) (hx : L A.x = 1) :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] {X : Submodule ℂ (Lp ℂ 2 ν)},
      C.IsTameLeviLine v hv hν X A → (A.model hϖ).HasKPLeviBlockCoefficient
        (A.coefficient L) (C.tameParameter v hv hν μ ϖ X) := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro ν hν hfin μ hμ X hA
  have hc := C.continuous_twisted_orbit v D ν hν hfin
  have hpar : C.tameParameter v hv hν μ ϖ X = kpCoverStandardParameter σ μ U hU ϖ A.τ A.ha A.hd E :=
    kpLocalSphericalParameter_eq hν μ j hc U hU E (kpCoverStandardTest σ μ U hU ϖ) X A.τ A.ha A.hd
      (kpCoverStandardTest_zero σ μ U hU ϖ) (kpCoverStandardTest_last_isUnit σ μ U hU ϖ) hA.2 hA.1
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) e := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology e.symm := by
    rw [← completion_topology_eq v]
    exact he.2
  rw [hpar]
  exact hasKPLeviBlockCoefficient_of_standardParameter hϖ (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (tameDiagonal C v) E e he₁ he₂ A.χ A.hε A.hu
    (WeilHilbertSymbol.kpFinitePlace_residue_natCast_ne_zero v hv) hgen A.τ A.hχ A.x L hx μ A.ha A.hd

end Langlands.KazhdanPatterson.KPTraceCoverData
