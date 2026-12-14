import Langlands.Covering.KazhdanPatterson.KPRankTwoTamePowerAction
import Langlands.Covering.KazhdanPatterson.KPRankTwoSelbergComparison
import Langlands.Covering.KazhdanPatterson.KPTameWordTrace

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option Elab.async false

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.Unramified Langlands.Automorphic RankTwoMoments

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Compatibility of a rank-two pair with the two standard tame eigenvalues. -/
def RankTwoTameScalars {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
    (u : Eigenvalues 2) (q : ℕ) (z : Pair) : Prop :=
  Hermitian z ∧ standardHeckeScalar E u 1 = (Real.sqrt q : ℂ) * RankTwoMoments.trace z ∧
    standardHeckeScalar E u 2 = det z

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv

/-- The uniformizer pair of a tame fixed discrete summand. The identification
with the two actual corner scalars uses the local power action formula. -/
theorem exists_tameOutside :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace (σ).Extension := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure (σ).Extension) [μ.IsHaarMeasure] (X : Submodule ℂ (Lp ℂ 2 ν)),
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    (∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ (D).lift.range, kpL2RightAction ν hν (j g) x = x) →
    let T := LocalFieldData.ofInstances Fv
    let u := C.tameParameter v hv hν μ T.uniformizerUnit X
    let E := CompletionPadic.padicField v
    ∃ z : Pair, KPOutsidePrincipalEmbedding hζ v C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property ν hν X z ∧
      (KPRankTwoTamePowerActionStatement → RankTwoTameScalars E u T.residueCardinality z) := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv 2
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro ν hν hfin μ hμ X hX hx T u E
  let U := kpLiftOpenSubgroup σ D
  have hD := C.tameSplit_normalized v hv
  have hU := isCompact_kpLiftOpenSubgroup hD
  have hc := C.continuous_twisted_orbit v D ν hν hfin
  obtain ⟨V, _, _, τ, ha, hi, his, hline⟩ := C.exists_tameTraceModel v hv ν hν hfin X hX
  obtain ⟨hu, hg⟩ := kpTraceIsotypic C v hX τ his hi
  have hne := IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc U hU X τ his hx ha.1
  have hd := hline hne
  have hσ (a b : Fin 2 → Fvˣ) : σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv 0 a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ 0 C.hc C.ρ C.hcoeff v a b
  let ε := kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
  let L : KPGenuineSmoothRep.{0,0} σ (D).topology ε := ⟨SmoothRep.of τ ha.1, hg⟩
  obtain ⟨x, hfix, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨P, hem, hp⟩ := exists_rankTwo_spherical_embedding Hv hσ (kpFinitePlace_rootsOfUnity_pow v)
    hD L hi ⟨x, hn, hfix⟩
  let z := P.rankTwoSphericalPair Hv hσ (kpFinitePlace_rootsOfUnity_pow v)
  refine ⟨z, ⟨D, hσ, P, C.isHomeomorph_twisted v D, hp, L, hi, his, hem⟩, ?_⟩
  intro H
  have : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨hh, hf⟩ := H Fv n (kpFinitePlace_natCast_ne_zero v)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) Hv (Or.inr rfl)
    (kpFinitePlace_rootsOfUnity_pow v) σ hσ D hD ε L P hi ha hne hem
  let f := kpCoverStandardTest σ μ U hU T.uniformizerUnit
  let y : fixedVectors τ U.toSubgroup := ⟨x, hfix⟩
  have hy : y ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hsc (i : Fin 3) : Hecke.cornerAction μ τ ha.1 U hU (f i) y = standardHeckeScalar E u i • y := by
    have he := kpLocalSphericalParameter_eq hν μ j hc U hU E f X τ ha hd
      (kpCoverStandardTest_zero σ μ U hU T.uniformizerUnit)
      (kpCoverStandardTest_last_isUnit σ μ U hU T.uniformizerUnit) his hx
    change u = _ at he
    rw [he]
    refine (cornerAction_eq_distribution_smul μ τ ha U hU hd (f i) y).trans ?_
    exact congrArg (fun c : ℂ => c • y) (kpSphericalTestParameter_spec μ τ ha U hU hd E f _ _ i).symm
  exact ⟨hh hu, smul_left_injective ℂ hy ((hsc 1).symm.trans (hf μ y).1),
    smul_left_injective ℂ hy ((hsc 2).symm.trans (hf μ y).2)⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
