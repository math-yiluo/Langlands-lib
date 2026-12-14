import Langlands.Covering.KazhdanPatterson.KPSignedSatakeComparison
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftFibre

/-! # Completing the spectral parameters off the support of a trace identity -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {n : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)}

namespace KPSphericalCuspidalFamily

local notation "I" => KPSphericalCuspidalFamily n r e V
local notation "W" => {v // v ∉ V}
local notation "P" => (W → Eigenvalues (r + 1))
local notation "C" => PositiveRankCuspidalClass K

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private theorem scalar_bound {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) (j : Fin (r + 2)) :
    ∃ B : ℝ, ∀ u : Eigenvalues (r + 1), KPUnitarySatakeParameter F u →
      ‖standardHeckeScalar F u j‖ ≤ B := by
  let h := standardHeckeElement F r j
  refine ⟨∫ g, ‖h g‖ ∂sphericalHaar F r, fun u hu => ?_⟩
  obtain ⟨χ, hχ⟩ := (satakeCharacter _ F r).1 u
  rw [← hχ j]
  exact (hu.bound_star hχ h).1

variable {X J : Type}

/-- The good-place trace comparison in which only nonzero terms carry spectral
conditions. Parameter values on zero terms can be arbitrary. -/
def SupportedWordComparison (L : I → X → Prop) (b : X → ℂ) (a : C → ℂ) (d : J → ℂ)
    (u : X ⊕ C ⊕ J → P) : Prop :=
  (∀ (w : W) (j : Fin (r + 2)), ∃ B : ℝ, ∀ k, Sum.elim b (Sum.elim a d) k ≠ 0 →
    ‖standardHeckeScalar (padicField w.val) (u k w) j‖ ≤ B) ∧
  (∀ l : List (W × Fin (r + 2) × Bool),
    let F := fun k => (l.map (heckeLetters (u k))).prod
    ∃ s t : ℂ, HasSum (fun x => b x * F (.inl x)) s ∧
      HasSum (fun A => a A * F (.inr (.inl A))) t ∧
      HasSum (fun j => d j * F (.inr (.inr j))) (t - s)) ∧
  (∀ x, b x ≠ 0 → ∀ i, L i x ↔ u (.inl x) = i.parameters) ∧
  (∀ i : I, a i.cusp ≠ 0 → u (.inr (.inl i.cusp)) = i.parameters) ∧
  (∀ A, a A ≠ 0 → KPHasIsobaricParameters (V := V) (IsobaricData.ofCuspidal A)
    (u (.inr (.inl A)))) ∧
  ∀ j, d j ≠ 0 → ∃ k, k ≠ 1 ∧ ∃ f : Fin k → C,
    KPIsobaricBlockProduct (V := V) f (u (.inr (.inr j)))

set_option maxHeartbeats 2600000 in
/-- Compatible fibres allow the extension across all zero terms, even when
there are no designated cuspidal classes. -/
theorem SupportedWordComparison.extend {L : I → X → Prop} {b : X → ℂ} {a : C → ℂ}
    {d : J → ℂ} {u : X ⊕ C ⊕ J → P} (h : SupportedWordComparison L b a d u)
    (hc : CompatibleFibres L) :
    ∃ v Q, WordTraceComparison L Q b a d v := by
  classical
  obtain ⟨hb, hm, hx, hi, ha, hd⟩ := h
  let c := Sum.elim b (Sum.elim a d)
  let M : I → X ⊕ C ⊕ J → Prop := fun i => Sum.elim (L i) (Sum.elim (· = i.cusp) (fun _ => False))
  have he (k) (i j : I) (h₁ : M i k) (h₂ : M j k) : i.parameters = j.parameters := by
    rcases k with x | A | z
    · exact hc.1 i j x h₁ h₂
    · apply (datum_eq_iff i j).mp
      exact congrArg IsobaricData.ofCuspidal ((show A = i.cusp from h₁).symm.trans h₂)
    · exact False.elim h₁
  have hg (k) (hk : c k ≠ 0) (i : I) (h₁ : M i k) : u k = i.parameters := by
    rcases k with x | A | z
    · exact (hx x hk i).mp h₁
    · change A = i.cusp at h₁
      subst A
      exact hi i hk
    · exact False.elim h₁
  let p₀ : P := fun _ => Eigenvalues.ofTuple (fun _ => 1)
  let v : X ⊕ C ⊕ J → P := fun k => if c k ≠ 0 then u k else
    if hk : ∃ i, M i k then hk.choose.parameters else p₀
  have hv (k) (hk : c k ≠ 0) : v k = u k := ite_eq_left hk
  have hv' (k) (i : I) (h₁ : M i k) : v k = i.parameters := by
    by_cases hk : c k ≠ 0
    · exact (hv k hk).trans (hg k hk i h₁)
    · have h₂ : ∃ j, M j k := ⟨i, h₁⟩
      unfold v
      rw [ite_eq_right hk, dite_eq_left h₂]
      exact he k _ i h₂.choose_spec h₁
  let Q : X → Prop := fun x => b x ≠ 0 ∨ ∃ i, L i x
  refine ⟨v, Q, ?_, ?_, fun i => hv' _ i rfl, ?_, fun _ h => .inl h, ?_, ?_⟩
  · intro w j
    obtain ⟨B, hB⟩ := hb w j
    obtain ⟨D, hD⟩ := scalar_bound (padicField w.val) j
    refine ⟨max B (max D ‖standardHeckeScalar (padicField w.val) (p₀ w) j‖), fun k => ?_⟩
    by_cases hk : c k ≠ 0
    · rw [hv k hk]
      exact le_max_of_le_left (hB k hk)
    apply le_max_of_le_right
    by_cases h₁ : ∃ i, M i k
    · rw [hv' k _ h₁.choose_spec]
      exact le_max_of_le_left (hD _ (h₁.choose.unitary w))
    · unfold v
      rw [ite_eq_right hk, dite_eq_right h₁]
      exact le_max_right _ _
  · intro l
    obtain ⟨s, t, hs, ht, hz⟩ := hm l
    have hw (k) : c k * (l.map (heckeLetters (u k))).prod =
        c k * (l.map (heckeLetters (v k))).prod := by
      by_cases hk : c k ≠ 0
      · rw [hv k hk]
      · simp [not_ne_iff.mp hk]
    exact ⟨s, t, hs.congr_fun (fun x => (hw (.inl x)).symm), ht.congr_fun (fun A => (hw (.inr (.inl A))).symm),
      hz.congr_fun (fun j => (hw (.inr (.inr j))).symm)⟩
  · intro i x
    refine ⟨fun h₁ => ⟨.inr ⟨i, h₁⟩, hv' (.inl x) i h₁⟩, ?_⟩
    rintro ⟨h₁ | ⟨j, hj⟩, hp⟩
    · exact (hx x h₁ i).mpr ((hv (.inl x) h₁).symm.trans hp)
    · rw [hc.2 i j (hp.symm.trans (hv' (.inl x) j hj))]
      exact hj
  · intro A hA
    rw [hv (.inr (.inl A)) hA]
    exact ha A hA
  · intro j hj
    rw [hv (.inr (.inr j)) hj]
    exact hd j hj

end KPSphericalCuspidalFamily


attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K w))}
  {hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings w)}
  {s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension}
  {hs : ∀ w (x : J w), (s w x).right = x.val}

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D₀ σ)} {hν : IsKPQuotientRightInvariant D₀ σ ν}
  (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)

variable {B : Set (Submodule ℂ (Lp ℂ 2 ν))}

set_option hygiene false in
local notation "fibre" => kpOutsideLiftFibre (hν := hν) (hε := hε) (e := e) (V := V) B

include hcoeff he in
/-- The good-place lift relation meets both compatibility requirements for
extending parameters and reconstructing the simultaneous expansion. -/
theorem kpOutsideLiftFibre_compatible :
    KPSphericalCuspidalFamily.CompatibleFibres (fun i x => x ∈ fibre i) := by
  constructor
  · intro i j x hi hj
    exact (kpOutsideLiftSpectrum_eq_iff hcoeff he ⟨i, hi⟩ i).mpr hi |>.symm.trans
      ((kpOutsideLiftSpectrum_eq_iff hcoeff he ⟨i, hi⟩ j).mpr hj)
  · intro i j hij
    funext x
    exact propext ⟨fun h => (kpOutsideLiftFibre_mem_iff hcoeff he h).mpr hij,
      fun h => (kpOutsideLiftFibre_mem_iff hcoeff he h).mpr (Eq.symm hij)⟩

end Langlands.KazhdanPatterson
