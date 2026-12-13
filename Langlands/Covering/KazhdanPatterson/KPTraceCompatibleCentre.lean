import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre
import Langlands.Covering.KazhdanPatterson.KPTraceGlobalCentre

/-! # A global pair of central characters for the trace comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Automorphic NumberField KTheory IsDedekindDomain
open GeneralLinear (scalar)
open Langlands.Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction

theorem t2Space_of_group_local_homeomorph {X Y : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [TopologicalSpace Y] [T1Space Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) : T2Space X := by
  have : T1Space X := by
    apply t1Space_iff_specializes_imp_eq.mpr
    intro x y h
    obtain ⟨U, hU, hy, hi⟩ := hf.isLocallyInjective y
    exact hi (h.mem_open hU hy) hy (h.map hf.continuous).eq
  infer_instance

namespace WeilHilbertSymbol

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "Lh" => adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff
local notation "G" => Subgroup.center E

/-- The corrected scalar power homomorphism restricted to one place. -/
def placeCentralPower (v : KTheory.NumberFieldPlace K) : (placeCompletion K v)ˣ →* G :=
  (Lh).comp (kpPlaceIdeleInclusion v)

local notation "Lv" => placeCentralPower hζ c hc ρ hJ s hs hcoeff

theorem placeCentralPower_finite (v : HeightOneSpectrum (𝓞 K))
    (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    (Lv (.inl v) a).val = kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs
      (scalarPowerLift (kpFinitePlaceTwistedCocycle hζ v c hc ρ) n a) :=
  adelicScalarPower_twisted hζ v c hc ρ hJ s hs hcoeff a

theorem placeCentralPower_infinite (v : NumberField.InfinitePlace K) (a : v.Completionˣ) :
    (Lv (.inr v) a).val = (D₀).localEmbedding (.inr v)
      ((kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs (.inr v)).symm
        (scalarPowerLift (kpNumberFieldLocalBruhatCocycle hζ c hc ρ (.inr v)) n a)) :=
  adelicScalarPower_place hζ c hc ρ hJ s hs hcoeff (.inr v) a

variable (hTor : Function.Injective (typeATorusQuotientProjection (r + 1) K))
local notation "σ" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  [CompactSpace (AdeleQuotient K)]

include hOpen hπ in
set_option maxHeartbeats 900000 in
theorem exists_trace_central_characters (ε : rootsOfUnity n K →* ℂˣ)
    (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hinf : IsCuspidalRealizationSphericalAtInfinity S)
    (V : Finset (HeightOneSpectrum (𝓞 K)))
    (hsph : ∀ w ∉ V, ∃ f : S.realization.Space, f ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r + 1) w, S.realization.localRepresentation w k f = f)
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    {W : V → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v : V, Representation ℂ
      (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v.val).Completion) (W v))
    (ω : ∀ v : V, (HeightOneSpectrum.adicAbv K v.val).Completionˣ →* ℂˣ)
    (ht : ∀ v, IsCuspidalRealizationLocalComponent S v.val
        (MonoidHom.comp (τ v) (Matrix.GeneralLinearGroup.map (e v.val).toRingHom)) ∧
      HasScalarCharacter (τ v) scalar (ω v) ∧
      ∀ b : rootsOfUnity n (HeightOneSpectrum.adicAbv K v.val).Completion, ω v b.val = 1) :
    letI := (D₀).adelicTopology
    ∃ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (η : G →* ℂˣ),
      S.HasCentralCharacter χ ∧ (∀ v, ω v = kpTraceLocalCharacter v.val χ (e v.val)) ∧
      (∀ a, ‖(χ a : ℂ)‖ = 1) ∧ Continuous η ∧ (∀ z, ‖(η z : ℂ)‖ = 1) ∧
      (∀ a, η ⟨inl (D₀).cocycle a, (D₀).cocycle.inl_mem_center a⟩ = ε a) ∧
      (∀ z : G, z.val ∈ kpAutomorphicSubgroup D₀ σ → η z = 1) ∧
      ∀ v a, η (Lv v a) = centralIdeleCharacter K χ (kpPlaceIdeleInclusion v a) := by
  obtain ⟨χ, hu, hχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S hS
  have hv (v : V) : ω v = kpTraceLocalCharacter v.val χ (e v.val) :=
    eq_kpTraceLocalCharacter hχ v.val (e v.val) (ht v).1 (ht v).2.1
  have hl := centralIdeleCharacter_local_torsion hχ (NeZero.ne n) hinf V hsph e
    (fun v b => by rw [← hv v]; exact (ht v).2.2 b)
  have hfield : ∀ v, T2Space (KTheory.placeCompletion K v) := by
    intro v
    cases v with
    | inl v => exact inferInstanceAs (T2Space (HeightOneSpectrum.adicAbv K v).Completion)
    | inr v => exact inferInstanceAs (T2Space v.Completion)
  have : ∀ v, T2Space ((D₀).localCocycle v).Extension :=
    fun v => t2Space_of_group_local_homeomorph (hπ v)
  obtain ⟨η, hcη, huη, he, hk, hp⟩ := exists_unitary_adelic_central_character
    hζ c hc ρ hJ s hs hcoeff σ
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    hOpen hπ (Nat.succ_pos r) ε (centralIdeleCharacter K χ).toMonoidHom
    (centralIdeleCharacter K χ).continuous (fun x => hu (ideleClassMap K x))
    (centralIdeleCharacter_principal K χ) (centralIdeleCharacter_positive_of_splitCentre hχ hS) hl
  exact ⟨χ, η, hχ, hv, hu, hcη, huη, he, hk, fun v a => hp (kpPlaceIdeleInclusion v a)⟩

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
