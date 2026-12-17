import Langlands.Covering.KazhdanPatterson.KPFixedCentreComplexAverage
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitalStarFactors
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicScalarPower

/-! # Full central averages of archimedean radial powers -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain
open GeneralLinear
open GeneralLinear.Iwasawa (diagonalUnits)
open GlobalClassFieldTheory.Reciprocity Automorphic TraceFormula
open AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (inl sectionMap)
open scoped Classical NNReal Matrix.Norms.Operator RestrictedProduct
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

namespace KPTraceCoverData
open KPArchRadial.ComplexPlace
section Character
variable {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "S" => (D).localCocycle w
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)

include hv in
/-- At a complex place the correction in the adelic scalar power is trivial. -/
theorem complex_scalarPower (a : Fˣ) :
    kpScalarPowerAtPlace hζ c C.hc C.ρ C.hJ C.s C.hs w a =
      (D).localEmbedding w (sectionMap S (scalar a) ^ n) := by
  let x := sectionMap S (scalar a)
  have hr : x.right = diagonalUnits (fun _ : Fin (r+1) => a) := by
    rw [diagonalUnits_const_eq_scalar]
    rfl
  have hp : kpNumberFieldAdelicProjection D ((D).localEmbedding w x) =
      scalar (kpPlaceIdeleInclusion w a) :=
    kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits D w x _ hr
  refine (WeilHilbertSymbol.adelicScalarPower_place hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff w a).symm.trans ?_
  rw [WeilHilbertSymbol.adelicScalarPower_eq hζ c C.hc C.ρ C.hJ C.s C.hs hp,
    WeilHilbertSymbol.ideleHilbertSelf_place, WeilHilbertSymbol.kpNumberFieldPlacePairing_of_isComplex hζ hv,
    MonoidHom.one_apply, MonoidHom.one_apply, inv_one, map_one, one_pow, map_one, one_mul, map_pow]

variable {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}

/-- The restricted global characters satisfy the character identity for
integration over the entire covered centre at a complex place. -/
theorem complex_centrePower_character
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (hΩ : Compat χ Ω) (b : rootsOfUnity n K) (a : Fˣ) :
    kpTraceCoverRestriction D Ω w (centrePower hv C (b,a)) =
      C.ε.val b * ((χ') χ w) (scalarToCenter a) := by
  have hl : ((χ') χ w) (scalarToCenter a) = centralIdeleCharacter K χ (kpPlaceIdeleInclusion w a) := by
    refine Eq.trans ?_ (kpTrace_linear_restriction 1 (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom hχ w a)
    apply congrArg ((ω) χ)
    apply Subtype.ext
    let q := kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
    apply congrArg q
    let insert := fun (d : DecidableEq V) =>
      letI := d
      RestrictedProduct.mulSingle J w (scalar a)
    exact congrArg insert (Subsingleton.elim (inferInstance : DecidableEq V) (Classical.typeDecidableEq V))
  obtain ⟨hz,ha⟩ := hΩ.2.2.2.2.2 w a
  rw [hl, ← ha, ← hΩ.2.2.2.1 b, ← map_mul]
  apply congrArg Ω
  apply Subtype.ext
  change (D).localEmbedding w (centrePower hv C (b,a)).val =
    inl (D).cocycle b * kpScalarPowerAtPlace hζ c C.hc C.ρ C.hJ C.s C.hs w a
  rw [centrePower_eq, map_mul, RestrictedProductCocycleData.localEmbedding_inl,
    C.complex_scalarPower hv]
end Character
end KPTraceCoverData

namespace KPArchRadial
open ComplexPlace KPTraceCoverData
open private continuous_linear continuous_cover from
  Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages
variable [IsTotallyComplex K]
  [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (placeCompletion K w)))]
  [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle w).Extension)]

/-- The central measures agree under the complex power coordinates at
infinity. The condition leaves every finite place unrestricted. -/
def HasArchCentreMeasures (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    (p : ∀ w : V, Measure (Subgroup.center (B w))) : Prop :=
  ∀ v : NumberField.InfinitePlace K, IsCentreMeasurePair (IsTotallyComplex.isComplex v) C (Nat.succ_pos r)
    (m (.inr v)) (p (.inr v))

variable [∀ w : KTheory.NumberFieldPlace K, BorelSpace (Subgroup.center (GeneralLinear (r+1) (placeCompletion K w)))]

variable [∀ w : KTheory.NumberFieldPlace K, BorelSpace (Subgroup.center (C.datum.localCocycle w).Extension)] in

/-- Preserve the given finite Haar measures while synchronizing the infinite ones. -/
theorem exists_archCentreMeasures (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    [∀ w, (m w).IsHaarMeasure] (p : ∀ w : V, Measure (Subgroup.center (B w)))
    [∀ w, (p w).IsHaarMeasure] :
    ∃ q : ∀ w : V, Measure (Subgroup.center (B w)), (∀ w, (q w).IsHaarMeasure) ∧
      HasArchCentreMeasures C m q ∧ ∀ v, q (.inl v) = p (.inl v) := by
  choose t ht he using fun v : NumberField.InfinitePlace K =>
    exists_centreMeasurePair (IsTotallyComplex.isComplex v) C (Nat.succ_pos r) (m (.inr v))
  refine ⟨Sum.rec (motive := fun w : V => Measure (Subgroup.center (B w)))
    (fun v => p (.inl v)) t,?_,he,fun _ => rfl⟩
  rintro (v|v)
  · exact inferInstanceAs (p (.inl v)).IsHaarMeasure
  · exact ht v

variable {C}
/-- Central averages of radial convolution powers match at infinity, for
compatible global characters with the ordinary character trivial on positive real ideles. -/
theorem HasArchPowerFactors.averagedMatch
    [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    {μ : Measure (GeneralLinear (r+1) ℂ)} [IsHaarMeasure μ] {R : NumberField.InfinitePlace K → ℝ} {j : ℕ}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    [∀ w, (m w).IsHaarMeasure]
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (h : HasArchPowerFactors C μ R j f u) (hm : HasArchCentreMeasures C m p)
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (hΩ : Compat χ Ω) :
    C.HasOrbitalInfiniteStarMatching (kpTensorCentralAverages m ((χ') χ) f)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) := by
  apply kpTraceInfiniteMatch.of_trivial_sign C _ _ (Or.inr inferInstance)
  intro x hx v
  unfold kpTensorCentralAverages
  rw [h.1 v,h.2 v]
  exact IsCentreMeasurePair.powers_match (IsTotallyComplex.isComplex v) C (Nat.succ_pos r) μ
    (hm v) _ _ (continuous_linear (r := r) χ (.inr v)) (continuous_cover C hΩ.2.1 (.inr v))
    (C.complex_centrePower_character (IsTotallyComplex.isComplex v) hχ hΩ) (R v) j x hx.isRegularSemisimple

end KPArchRadial
end Langlands.KazhdanPatterson
