import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedPlaces
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameCompatibility
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameWitness
import Langlands.Covering.KazhdanPatterson.KPTraceSatakeFamily

/-! # Local spherical targets with a corrected central character -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open private principal_of_system from Langlands.Covering.KazhdanPatterson.KPCuspidalPrincipalSeries
open private fixedTupleWitness KPTraceCoverData.seriesForTuple from
  Langlands.Covering.KazhdanPatterson.KPFixedCentreTameWitness

namespace KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits)
open CompletionPadic PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
open Langlands.Unramified.SphericalExistence Langlands.HarmonicAnalysis Langlands.CompactSplitting
open Langlands.BaseChange Langlands.TraceFormula
open NormalizedTwoCocycle.Extension (inl)

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

section Principal
variable {V : Finset (Global.FinitePlace K)}

private theorem principal_at (S : CuspidalOperatorRealization K r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hs : KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass))
    (w : {v // v ∉ V}) :
    ∃ z : Fin (r+1) → ℂˣ,
      Eigenvalues.ofTuple z = kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w ∧
      (kpCompletionPrincipalSeries w.val (e w.val) z).IsIrreducible ∧
      IsCuspidalRealizationLocalComponent S w.val
        ((kpCompletionPrincipalSeries w.val (e w.val) z).comp
          (Matrix.GeneralLinearGroup.map (e w.val).toRingHom)) := by
  obtain ⟨T, he, _, s, hsV, ht⟩ := hs
  rw [PositiveRankCuspidalClass.ofFixedRank_injective r he] at ht
  rw [kpLinearParameters_apply S hS s hsV ht]
  obtain ⟨z, hz, _, hi, hloc⟩ := principal_of_system hS ht w.val (fun hw => w.property (hsV hw))
  let a := Matrix.GeneralLinearGroup.map (n := Fin (r+1)) (e w.val).toRingHom
  let π := kpCompletionPrincipalSeries w.val (e w.val) z
  have he : π.comp a = principalSeriesOfTuple (padicField w.val) z := by
    apply MonoidHom.ext
    intro g
    apply congrArg (principalSeriesOfTuple (padicField w.val) z)
    ext j k
    simp [a]
  have hs : Function.Surjective a := by
    intro g
    refine ⟨Matrix.GeneralLinearGroup.map (e w.val).symm.toRingHom g, ?_⟩
    ext j k
    simp [a]
  exact ⟨z, hz, (Clifford.isIrreducible_comp_iff_of_surjective a hs π).mp
    (he.symm ▸ hi), he.symm ▸ hloc⟩

end Principal

variable
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "D" => C.tameSplit v hv
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "E" => CompletionPadic.padicField v
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

local notation "Ωv" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v

local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ

/-- A spherical character lift with a specified local centre and specified
standard parameter. The central character is given in the coordinates used
for the spherical splitting. -/
def LocalSphericalTarget (S : CuspidalOperatorRealization K r)
    (χ : Subgroup.center G →* ℂˣ) (u : Eigenvalues (r+1)) : Prop :=
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ),
      GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation Fv) ϖ →
      ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
        (τ : Representation ℂ G V) (π : Representation ℂ (GeneralLinear (r+1) Fv) W)
        (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1),
        IsCuspidalRealizationLocalComponent S v
          (π.comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)) ∧
        IsKPCharacterLiftWithCentre hn κ Hv c D εv χ τ π ∧ C.tameModelParameter v hv μ ϖ τ ha hd = u

private theorem localSphericalTarget_of_tuple (he : Continuous (e v) ∧ Continuous (e v).symm)
    {S : CuspidalOperatorRealization K r} (χ : Subgroup.center G →* ℂˣ)
    (z : Fin (r+1) → ℂˣ) (hi : (kpCompletionPrincipalSeries v (e v) z).IsIrreducible)
    (hl : IsCuspidalRealizationLocalComponent S v
      ((kpCompletionPrincipalSeries v (e v) z).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    (hω : IsKPTameTupleCentre E (e v) σ D (kpFinitePlace_rootsOfUnity_pow v) εv z χ) :
    C.LocalSphericalTarget e v hv S χ (Eigenvalues.ofTuple z) := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro μ hμ ϖ hϖ
  have hdiag (a b : Fin (r+1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  obtain ⟨P, hc, hp, hirr, had, hd⟩ := KPTraceCoverData.seriesForTuple C v hv e he hdiag z hi χ hω
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v) := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact he.2
  obtain ⟨V, av, mv, τ, ha, hd', hu, ht⟩ := fixedTupleWitness (P := P) (z := z) («D» := D) (ε := εv) («hn» := hn)
    («κ» := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
    hϖ Hv c (C.tameSplit_normalized v hv) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    (Or.inr rfl) hdiag E (e v) he₁ he₂
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ 0 C.hc C.ρ C.hcoeff v)
    χ hi hc hp hirr had hd μ
  exact ⟨V, _, av, mv, _, _, τ, kpCompletionPrincipalSeries v (e v) z,
    ha, hd', hl, ht, hu⟩

section Corrected
variable {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {V : Finset (Global.FinitePlace K)} (w : {v // v ∉ V})
local notation "v₀" => w.val
local notation "σ₀" => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Ω₀" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs w.val Ω
local notation "ε₀" => kpFinitePlaceCoefficientCharacter hζ v₀ C.ε.val C.ε.property

/-- Each corrected outside place has a spherical target for the actual
ordinary cuspidal component. -/
theorem localSphericalTarget_corrected
    (hw : (Sum.inl v₀ : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e v₀) ∧ Continuous (e v₀).symm)
    (heK : ∀ x : K, e v₀ (algebraMap K (FiniteCompletion K v₀) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v₀).Completion x)
    {S : CuspidalOperatorRealization K r} (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hs : KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass))
    (hω : S.HasCentralCharacter ω)
    (hΩ : letI := C.topology
          IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val ω Ω)
    {δ : (σ₀).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K v₀).Completion}
    (hδ : IsLevelCorrection σ₀ (C.tameSplit v₀ hw) ε₀ Ω₀ δ) :
    C.LocalSphericalTarget e v₀ hw S ((Ω₀).comp (Subgroup.centerCongr hδ.equiv).toMonoidHom)
      (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) := by
  let := C.topology
  obtain ⟨z,hz,hi,hl⟩ := principal_at e S hS hs w
  rw [← hz]
  refine C.localSphericalTarget_of_tuple e v₀ hw he _ z hi hl ?_
  have hε := hΩ.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v₀ C.ε.property
  refine ⟨?_,hδ.unramified hε,?_⟩
  · intro b
    refine Eq.trans (congrArg Ω₀ (Subtype.ext ?_)) (hε b)
    exact hδ.preserves.coeff b
  intro a
  have hχ : Classification.HasScalarCharacter (kpCompletionPrincipalSeries v₀ (e v₀) z)
      GeneralLinear.scalar (kpTupleScalarCharacter (padicField v₀) (e v₀) z) :=
    kpTupleLinearSeries_scalar (padicField v₀) (e v₀) z
  refine Eq.trans (congrArg Ω₀ (Subtype.ext (a2 := ⟨_, scalarPowerLift_mem_center σ₀ n (kpFinitePlace_rootsOfUnity_pow v₀) a⟩) ?_)) ?_
  · exact hδ.preserves.scalar a
  exact (hΩ.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v₀ a
    (scalarPowerLift_mem_center σ₀ n (kpFinitePlace_rootsOfUnity_pow v₀) a)).trans
      ((hl.scalar_eq_place v₀ hω hχ he.2 heK a).symm.trans (kpTupleScalarCharacter_apply _ _ _ a))

end Corrected
end KPTraceCoverData
end Langlands.KazhdanPatterson
