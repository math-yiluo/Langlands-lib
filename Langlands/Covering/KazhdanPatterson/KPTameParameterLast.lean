import Langlands.Covering.KazhdanPatterson.KPTameWordTrace
import Langlands.Representation.Unramified.TopHeckeOperator
import Langlands.Automorphic.ConstantSpectralPresentation

/-! # The last standard coefficient of a tame parameter -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Correspondence Langlands.Unramified
attribute [local instance] trivialCoefficientAction

/-- The central operator in the last standard test, before restriction
to a fixed space. -/
def kpScalarPowerOperator {F : Type} [Field F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (a : Fˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ σ.Extension V) : Module.End ℂ V :=
  τ (scalarPowerLift σ n a)

/-- The top standard coefficient is the scalar by which the scalar power
lift acts on the fixed line. -/
theorem kpCoverStandardParameter_last {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
    [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
    [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
    (μ : Measure σ.Extension) [μ.IsHaarMeasure] (K : OpenSubgroup σ.Extension)
    (hK : IsCompact (K : Set σ.Extension)) (ϖ : Fˣ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ σ.Extension V)
    (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ K.toSubgroup) = 1)
    {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) (b : ℂ)
    (hb : ∀ x : V, kpScalarPowerOperator σ ϖ τ x = b • x) :
    elementaryCoefficient (kpCoverStandardParameter σ μ K hK ϖ τ ha hd E) (r+1) = b := by
  rw [← standardHeckeScalar_last E, kpCoverStandardParameter_spec, kpCoverStandardTest_last]
  let z := scalarPowerLift σ n ϖ
  have hz : z ∈ Subgroup.normalizer (K.toSubgroup : Set σ.Extension) :=
    Subgroup.center_le_normalizer _ (scalarPowerLift_mem_center σ n (fun a => Subtype.ext a.property) ϖ)
  have : Nontrivial (fixedVectors τ K.toSubgroup) := Module.nontrivial_of_finrank_eq_succ hd
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors τ K.toSubgroup)
  apply smul_left_injective ℂ hx
  refine (cornerAction_eq_distribution_smul μ τ ha K hK hd
    (Hecke.HeckeAlgebra.Corner.doubleCoset K hK μ z) x).symm.trans ?_
  apply Subtype.ext
  exact (Hecke.doubleCosetOperator_coe_of_mem_normalizer K hK μ τ ha.1 hz x).trans (hb x)

namespace KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v

/-- If the integral subgroup fixes a nonzero vector in the summand, the
last coefficient of the tame parameter records the action of the local
scalar power on the summand. -/
theorem tameParameter_last :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ) {X : Submodule ℂ (Lp ℂ 2 ν)},
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    (∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ (D).lift.range, kpL2RightAction ν hν (j g) x = x) →
    ∀ b : ℂ, (∀ x ∈ X, kpL2RightAction ν hν (j (scalarPowerLift σ n ϖ)) x = b • x) →
      elementaryCoefficient (C.tameParameter v hv hν μ ϖ X) (r+1) = b := by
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
  intro ν hν hfin μ hμ ϖ X hX hx b hb
  have hc := C.continuous_twisted_orbit v D ν hν hfin
  obtain ⟨W, _, _, τ, ha, hi, his, hline⟩ := C.exists_tameTraceModel v hv ν hν hfin X hX
  have hd := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc U hU X τ his hx ha.1)
  have he : C.tameParameter v hv hν μ ϖ X = kpCoverStandardParameter σ μ U hU ϖ τ ha hd E :=
    kpLocalSphericalParameter_eq hν μ j hc U hU E (kpCoverStandardTest σ μ U hU ϖ) X τ ha hd
      (kpCoverStandardTest_zero σ μ U hU ϖ) (kpCoverStandardTest_last_isUnit σ μ U hU ϖ) his hx
  rw [he]
  apply kpCoverStandardParameter_last
  obtain ⟨T, ⟨hTX, hT⟩, hne⟩ := his.1
  let R : Representation ℂ G (Lp ℂ 2 ν) := (kpL2RightAction ν hν).comp j
  let f : τ.IntertwiningMap R := ⟨T, fun g => LinearMap.ext (hT g)⟩
  have hf : Function.Injective T :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right fun he =>
      hne (congrArg Representation.IntertwiningMap.toLinearMap he)
  unfold kpScalarPowerOperator
  intro x
  exact hf (by rw [hT, hb _ (hTX x), map_smul])

end Local
end KPTraceCoverData
end Langlands.KazhdanPatterson
