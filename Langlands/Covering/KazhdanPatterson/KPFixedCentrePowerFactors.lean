import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages
import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarMatch
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceSelectedTest
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Matching tensor factors at a selected finite place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)
open JacquetLanglands BaseChange GeneralLinear.Iwasawa KTheory Global
open scoped NNReal Classical
open private projected_rescaling from Langlands.Covering.KazhdanPatterson.KPTraceFiniteFactors

private theorem elliptic_average {F : Type} [Field F] {r : ℕ} {X : Type} [Group X]
    (p : X →* GeneralLinear r F) (hp : Function.Surjective p)
    [MeasurableSpace (Subgroup.center X)] (μ : Measure (Subgroup.center X))
    (η : Subgroup.center X →* ℂˣ) {u : X → ℂ} (h : ∀ y, u y ≠ 0 → IsRegularElliptic (p y))
    (x : X) (hx : centerAverage μ η u x ≠ 0) : IsRegularElliptic (p x) := by
  by_contra hn
  apply hx
  unfold centerAverage
  apply integral_eq_zero_of_ae
  filter_upwards with z
  apply mul_eq_zero_of_left
  by_contra hz
  have hc : p z.val ∈ Subgroup.center (GeneralLinear r F) := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨a,rfl⟩ := hp y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property a]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨a,ha⟩ := hc
  have he := h _ hz
  rw [map_mul,← ha,kpTrace_elliptic_scalar_iff] at he
  exact hn he

namespace KPTraceCoverData
set_option maxRecDepth 7000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "σ" => (D).localCocycle (.inl v)
local notation "W" => (T).Extension
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
open kpTraceCentreCoordinates
open private continuous_linear continuous_cover from
  Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages
open TraceFormula AdelicBlockDeterminantCharacter
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r)
  (kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom) w
local notation "η" => fun Ω => kpTraceCoverRestriction D Ω w
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i

variable [t : TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension]
  [IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension]
  [Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)]
  [MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion))]
  [MeasurableSpace (Subgroup.center (C.datum.localCocycle (.inl v)).Extension)]

/-- Uniform scales for regular power tests, with a support implication
when the initial covered test lies over elliptic powers. -/
def HasPowerFactors (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    (a b : ℝ≥0) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) : Prop :=
  ∀ u : SchwartzBruhat W, Function.support u ⊆ kpRegularPowerLocus T →
    ∃ f : SchwartzBruhat G, (∀ x, f x = kpStarPullback hn κ H c εᵥ u x) ∧
    let l := (a : ℂ) • (f : G → ℂ)
    let y := C.kpTraceSelectedFactor v b u
    let g := centerAverage m ((ξ) χ) l
    let z := centerAverage p ((η) Ω) y
    C.LocalTest w l y ∧ IsLocallyConstant l ∧ IsLocallyConstant y ∧
    IsKPPowerMatch hn κ H c g (z ∘ C.traceLocalEquiv v) ∧
    (Function.support u ⊆ kpEllipticPowerLocus T →
      IsEllipticSupported g ∧ ∀ x, z x ≠ 0 → IsRegularElliptic x.right)

omit [MeasurableSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center B)]
  [IsTopologicalGroup W] in
private theorem linear_elliptic {u : SchwartzBruhat W} {f : SchwartzBruhat G}
    (hf : ∀ x, f x = kpStarPullback hn κ H c εᵥ u x)
    (hu : Function.support u ⊆ kpEllipticPowerLocus T) : IsEllipticSupported f := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  intro x hx
  apply kpTrace_elliptic_of_power (n := n)
  by_contra h
  apply hx
  rw [hf,kpStarPullback,Finset.sum_eq_zero,mul_zero,zero_div]
  intro a _
  apply mul_eq_zero_of_left
  by_contra hy
  apply h
  have hp : projection T (kpTwistedStarMap hn κ H c x) = x ^ n := projection_kpTwistedStarMap hn κ H c x
  simpa only [map_mul, projection_inl, one_mul, hp] using (hu hy).1

private theorem open_units_ker (ω : Fˣ →* ℂˣ) (hω : Continuous ω) :
    IsOpen (ω.ker : Set Fˣ) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨A, _, hA⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨A, hA⟩
  exact isOpen_ker_of_continuous_complex_character ω hω

/-- Fix the two scales before choosing the central characters and the test.
The resulting central averages match on regular powers. -/
theorem exists_powerFactors [BorelSpace (Subgroup.center G)] [BorelSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    [m.IsHaarMeasure] [p.IsHaarMeasure]
    (S : LocalSplitData (projection T)) (ht : S.topology = t) :
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    Compat χ Ω → (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
    C.HasPowerFactors v m p a b χ Ω := by
  subst t
  let := S.topology
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology F (r+1)
  have := S.t2Space
  obtain ⟨_,_,_,h₂,hsc,hlc,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : T2Space B := h₂ w
  have : SecondCountableTopology B := hsc w
  have : LocallyCompactSpace B := hlc w
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let μ : Measure Fˣ := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have hd (x y : Fin (r+1) → Fˣ) : (T) (diagonalUnits x,diagonalUnits y) = torusPairing H c x y := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v x y
  obtain ⟨ν,hν,hmatch⟩ := exists_kpPowerMatch hn κ H c (Nat.succ_pos r)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl) hd S μ
  have hj : IsHomeomorph j := C.isHomeomorph_twisted v S
  obtain ⟨a,ha,hl⟩ := exists_kpTrace_scalar_rescaling (Nat.succ_pos r) m μ
  obtain ⟨b,hb,hc⟩ := projected_rescaling j hj p ν (inl T) (T).inl_mem_center (εᵥ).val
  refine ⟨a,b,ha,hb,?_⟩
  intro χ Ω h hχ u hu
  obtain ⟨f,hf,hm⟩ := hmatch εᵥ u hu
  let ξ₀ : Subgroup.center G →* ℂˣ := (ξ) χ
  have hc₀ : Continuous ξ₀ := continuous_linear (r := r) χ w
  let ω : Fˣ →* ℂˣ := ξ₀.comp (scalarCenterContinuousEquiv (Nat.succ_pos r)).toMonoidHom
  have ho : IsOpen (ω.ker : Set Fˣ) := open_units_ker v ω
    (hc₀.comp (scalarCenterContinuousEquiv (Nat.succ_pos r)).continuous)
  have hε := h.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property
  have hη : ((η) Ω).comp (Subgroup.centerCongr (j).symm).toMonoidHom = Ωᵥ Ω :=
    MonoidHom.ext (fun z => C.coverRestriction_local v z)
  have hz : centerAverage p ((η) Ω) (C.kpTraceSelectedFactor v b u) = centerAverage ν (Ωᵥ Ω) u ∘ j :=
    hc _ _ (continuous_cover C h.2.1 w) hη hε u
  let U := kpTraceProjectedFactor (inl T) (εᵥ).val u
  have hi : Continuous (j).symm := ((Equiv.isHomeomorph_iff (j).toEquiv).mp hj).2
  let e : B ≃ₜ W := { (j).toEquiv with continuous_toFun := hj.continuous, continuous_invFun := hi }
  refine ⟨f,hf,⟨continuous_const.smul f.continuous,
    f.hasCompactSupport.comp_left (mul_zero (a : ℂ)),continuous_const.smul (U.continuous.comp hj.continuous),
    (U.hasCompactSupport.comp_homeomorph e).comp_left (mul_zero (b : ℂ)),C.kpTraceSelectedFactor_genuine v b u⟩,
    f.locallyConstant.comp (fun x => (a : ℂ) * x),
    (U.locallyConstant.comp_continuous hj.continuous).comp (fun x => (b : ℂ) * x),?_,?_⟩
  · have he : j ∘ C.traceLocalEquiv v = id := funext (fun x => (j).apply_symm_apply x)
    rw [hl ((ξ) χ) ω (fun _ => rfl) f,hz,Function.comp_assoc,he,Function.comp_id]
    exact hm ω (Ωᵥ Ω) ho hε (fun z h₀ =>
      (h.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v z h₀).trans
        (linearRestriction_scalar (r := r) v hχ z).symm)
  · intro he
    have hf' := C.linear_elliptic v hf he
    refine ⟨elliptic_average (MonoidHom.id G) Function.surjective_id m ((ξ) χ) ?_,
      elliptic_average (projection σ) (projection_surjective σ) p ((η) Ω)
        (C.kpTraceSelectedFactor_elliptic v b u (fun _ hx => (he hx).1))⟩
    exact fun x hx => hf' x (fun h₀ => hx (by simp [h₀]))

end KPTraceCoverData
end Langlands.KazhdanPatterson
