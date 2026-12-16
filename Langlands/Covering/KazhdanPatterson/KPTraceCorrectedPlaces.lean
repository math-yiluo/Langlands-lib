import Langlands.Covering.KazhdanPatterson.KPTraceOutsideCentre
import Langlands.Covering.KazhdanPatterson.KPTracePowerCoordinate

/-! # Simultaneous normalization of the outside central characters -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => fun w => projection ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open Langlands.ClassFieldTheory.Global.Artin
open Langlands.Automorphic.ContinuousRationalFunctions
open Langlands.Correspondence
private local instance scalarCentralRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance scalarCentralStableAddCommGroup (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralRealizationAddCommGroup {d : ℕ} (S : OperatorRealization K d) :
    AddCommGroup S.Space := Submodule.addCommGroup _
set_option maxRecDepth 6000
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ε" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "F" => fun v => (HeightOneSpectrum.adicAbv K v).Completion
local notation "V₀" => Global.FinitePlace K
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

open private WeilHilbertSymbol.kpFinitePlaceHilbertPairing_radical from
  Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots

/-- A tame correction at each outside place, trivial outside the finite set `T`. -/
def CorrectedPlaces (Ω : Z →* ℂˣ) (S₀ T : Finset V₀)
    (hv : ∀ w : {v // v ∉ S₀}, (Sum.inl w.val : V) ∈ tame)
    (δ : ∀ w : {v // v ∉ S₀}, ((σ) w.val).Extension →* rootsOfUnity n ((F) w.val)) : Prop :=
  S₀ ⊆ T ∧ C.OutsideCentre Ω T ∧
    ∀ w : {v // v ∉ S₀}, IsLevelCorrection ((σ) w.val) (C.tameSplit w.val (hv w)) ((ε) w.val) (Ωᵥ w.val Ω) (δ w) ∧
      (w.val ∉ T → δ w = 1)

theorem exists_placeCorrection (v : V₀) (hv : (Sum.inl v : V) ∈ tame)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    (ξ : Subgroup.center ((L) (.inl v)) →* ℂˣ)
    (hξ : ∀ z, ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) z) =
      centralIdeleCharacter K χ (kpPlaceIdeleInclusion (.inl v) z))
    (hl : ∀ z, z.val ∈ (I) (.inl v) → ξ z = 1) :
    letI := C.topology
    letI := C.group
    Compat χ Ω → ∃ δ, IsLevelCorrection ((σ) v) (C.tameSplit v hv) ((ε) v) (Ωᵥ v Ω) δ := by
  let := C.topology
  let := C.group
  intro h
  have hd (a b : Fin (r+1) → ((F) v)ˣ) : (σ) v (Iwasawa.diagonalUnits a, Iwasawa.diagonalUnits b) =
      torusPairing (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  refine exists_levelCorrection ((σ) v) (C.tameSplit v hv) (kpFinitePlace_natCast_ne_zero v)
    (C.tameSplit_normalized v hv) _ c hd (Nat.succ_pos r) (kpFinitePlaceHilbertPairing_swap hζ v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing_radical hζ v)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) _ _ ?_
  intro a ha
  refine (h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v a _).trans ((hξ a).symm.trans (hl _ ?_))
  change scalar a ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings (.inl v))
  rw [kpNumberFieldIntegralRings_finite_eq v]
  exact ha

/-- Only finitely many places need a change of coordinates, even when the
original covering character has additional ramification outside `S₀`. -/
theorem RealizesTensor.exists_correctedPlaces [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η)
    [CompactSpace (AdeleQuotient K)] {S : CuspidalOperatorRealization K r} (hχ : S.HasCentralCharacter χ)
    {S₀ : Finset (Global.FinitePlace K)}
    (hn : ∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (hs : ∀ v ∉ S₀, ∃ f : S.realization.Space, f ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v k f = f) :
    ∃ T δ, C.CorrectedPlaces Ω S₀ T (fun w => hn w.val w.property) δ := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨T,hT,hΩ⟩ := C.exists_outsideCentre Ω S₀ h.1.2.1
  let W := {v // v ∉ S₀}
  have hv (w : W) : (Sum.inl w.val : V) ∈ tame := hn w.val w.property
  have aux (w : W) : ∃ δ, IsLevelCorrection ((σ) w.val) (C.tameSplit w.val (hv w)) ((ε) w.val)
      (Ωᵥ w.val Ω) δ ∧ (w.val ∉ T → δ = 1) := by
    by_cases hw : w.val ∈ T
    · have hl := linear_unramified w.val hχ (hs w.val w.property) _ (h.2.2.2.1 w.val)
      obtain ⟨δ,hδ⟩ := C.exists_placeCorrection w.val (hv w) _ (h.2.2.2.1 w.val) hl h.1
      exact ⟨δ,hδ,fun h' => (h' hw).elim⟩
    · refine ⟨1,?_,fun _ => rfl⟩
      let := (C.tameSplit w.val (hv w)).topology
      refine ⟨IsLocallyConstant.one,fun _ _ => rfl,?_⟩
      intro z hz
      rw [MonoidHom.one_apply, map_one, one_mul, ← C.kpTrace_twisted_restriction w.val Ω]
      exact hΩ w.val hw (Subgroup.centerCongr (C.traceLocalEquiv w.val) z)
        ((C.traceLocalEquiv_level w.val (hv w) z.val).mpr hz)
  choose δ hδ using aux
  exact ⟨T,δ,hT,hΩ,hδ⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
