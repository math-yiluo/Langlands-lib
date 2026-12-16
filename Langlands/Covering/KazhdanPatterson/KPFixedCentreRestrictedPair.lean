import Langlands.Covering.KazhdanPatterson.KPFixedCentreCofiniteTrace
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalUnit
import Langlands.Covering.KazhdanPatterson.KPTraceTensorCharacters
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre

/-! # Compatible units of restricted test pairs -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Filter _root_.MeasureTheory
open scoped Classical NNReal

theorem IsKPRestrictedTest.eventually_unit {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] {K : ∀ i, Subgroup (G i)}
    {ω : ∀ i, Subgroup.center (G i) →* ℂˣ} {f : ∀ i, G i → ℂ}
    (h : IsKPRestrictedTest K ω f) : ∀ᶠ i in cofinite, kpTraceCentralLevelUnit (K i) (f i) := by
  filter_upwards [h.level] with i hi
  refine ⟨hi.2.1, fun x hx => ?_⟩
  obtain ⟨z,y,hy,rfl⟩ := hi.2.2 x hx
  exact ⟨z⁻¹,by rwa [Subgroup.coe_inv, inv_mul_cancel_left]⟩

namespace KPTraceCoverData
open GeneralLinear KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl)
open Global Automorphic CompletionPadic Correspondence Unramified KPSphericalCuspidalFamily
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => C.traceLocalEquiv v
local notation "B" => (C.datum.localCocycle (.inl v)).Extension
local notation "Z" => (Subgroup.center (σ).Extension).subtype
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "A" => kpFinitePlace_rootsOfUnity_pow (n := n) v
open TraceFormula
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "P" => KTheory.NumberFieldPlace K
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "ξ" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "ψ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ξ) χ)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i

/-- Restricted test families with the ordinary norm-one character attached
to `χ` and the full covered character `Ω`. -/
def HasRestrictedPair (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (f : ∀ i : P, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ)
    (u : ∀ i, (C.datum.localCocycle i).Extension → ℂ) : Prop :=
  IsKPRestrictedTest J ((ψ) χ) f ∧
    IsKPRestrictedTest C.datum.liftedLevel (kpTraceCoverRestriction C.datum Ω) u

variable {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {f : ∀ i, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
  {u : ∀ i, (C.datum.localCocycle i).Extension → ℂ}

theorem coverRestriction_local (z : Subgroup.center (σ).Extension) :
    kpTraceCoverRestriction C.datum Ω w (Subgroup.centerCongr j z) = Ωᵥ Ω z :=
  congrArg Ω (Subtype.ext (C.traceLocalEquiv_embedding v z.val).symm)

theorem linearRestriction_scalar (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (a : Fˣ) : (ψ) χ w (scalarCenterContinuousEquiv (Nat.succ_pos r) a) =
    centralIdeleCharacter K χ (kpPlaceIdeleInclusion w a) :=
  by
    refine Eq.trans ?_ (kpTrace_linear_restriction 1 (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom hχ w a)
    apply congrArg ((ξ) χ)
    apply Subtype.ext
    let q := kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
    apply congrArg q
    let insert := fun (d : DecidableEq P) =>
      letI := d
      RestrictedProduct.mulSingle J w (scalar a)
    exact congrArg insert (Subsingleton.elim (inferInstance : DecidableEq P) (Classical.typeDecidableEq P))

/-- At a tame place where the central level conditions hold, the local
factors are the compatible units used in spherical transfer. -/
theorem HasRestrictedPair.unitPair (h : C.HasRestrictedPair χ Ω f u)
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hv : w ∈ kpNumberFieldTamePlaces (K := K) n)
    (hz : ∀ z : Subgroup.center (σ).Extension, z.val ∈ (C.tameSplit v hv).lift.range → Ωᵥ Ω z = 1)
    (hl : kpTraceCentralLevelUnit (J w) (f w))
    (hc : kpTraceCentralLevelUnit (C.datum.liftedLevel w) (u w)) :
    C.IsTameUnitPair v (f w) (u w) := by
  let e := scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
  let η := ((ψ) χ w).comp e.toMonoidHom
  refine ⟨hv, η, Ωᵥ Ω, hΩ.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property, hz,
    fun a => (hΩ.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v a _).trans
      (linearRestriction_scalar v hχ a).symm, ?_, ?_⟩
  · have h1 : w ∈ kpNumberFieldTamePlaces (K := K) 1 := by
      change HeightOneSpectrum.adicAbv K v ((1 : ℕ) : K) = 1
      rw [Nat.cast_one, map_one]
    rw [adelicTameLinearLevel, ite_eq_left h1, kpNumberFieldIntegralRings_finite_eq v] at hl
    exact hl.spherical scalar e.toMulEquiv (fun _ => rfl) _ η (fun _ => rfl) (h.1.full w).2.1
  · have hlev := hc.pullback j (C.tameSplit v hv).lift.range (C.traceLocalEquiv_level v hv)
    apply hlev.spherical _ (MulEquiv.refl _) (fun _ => rfl) (Ωᵥ Ω) (Ωᵥ Ω) (fun _ => rfl)
    intro z x
    rw [Function.comp_apply, Function.comp_apply, map_mul, ← coverRestriction_local C v z]
    exact (h.2.full w).2.1 (Subgroup.centerCongr j z) _

/-- A compatible restricted pair admits one common finite exceptional set
for its spherical unit conditions. -/
theorem HasRestrictedPair.outsideUnits (h : C.HasRestrictedPair χ Ω f u)
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω) :
    ∃ V, C.HasOutsideUnits V f u := by
  have ht : Tendsto (Sum.inl : Global.FinitePlace K → P) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  have hs : ∀ᶠ x : Global.FinitePlace K in cofinite, C.IsTameUnitPair x (f (.inl x)) (u (.inl x)) := by
    filter_upwards [ht.eventually h.1.eventually_unit, ht.eventually h.2.eventually_unit,
      C.eventually_trivialOnTameCentre Ω hΩ.2.1] with x hl hc hx
    obtain ⟨hv,hz⟩ := hx
    exact h.unitPair C x hχ hΩ hv hz hl hc
  have hb := eventually_cofinite.mp hs
  exact ⟨hb.toFinset, fun i => not_not.mp fun hn => i.property (hb.mem_toFinset.mpr hn)⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
