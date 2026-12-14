import Langlands.Covering.KazhdanPatterson.KPTraceSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPTraceTameIsolation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSpan
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftTransport
import Langlands.Representation.Character.SeparationProof

/-! # Central support and propagation of outside lifts on the tame fibre -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Langlands.Automorphic
open GeneralLinear.Iwasawa Langlands.Unramified CompletionPadic

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

section Support
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {ε : A →* ℂˣ}

local notation "H" => Lp ℂ 2 ν

/-- An operator with range in the prescribed central eigenspace has zero
compression trace on every genuine discrete summand outside that sector. -/
theorem kpDiscreteTraceWeight_central {B : Set (Submodule ℂ H)}
    {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {T : H →L[ℂ] H}
    (hr : ∀ x, T x ∈ kpCentralEigenspace hν Ω)
    {X : Submodule ℂ H} (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    (hn : kpDiscreteTraceWeight B T X ≠ 0) : HasKPCentralAction ν hν Ω X := by
  refine (hx.central_dichotomy Ω).resolve_right fun ho => hn ?_
  unfold kpDiscreteTraceWeight
  split
  · rename_i h
    have : CompleteSpace X := h.2.completeSpace_coe
    have hz : X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL = 0 := by
      ext1 x
      change X.orthogonalProjectionOnto (T x) = 0
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact Submodule.orthogonal_le ho ((kpCentralEigenspace hν Ω).le_orthogonal_orthogonal (hr x))
    change operatorTrace (X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL) = 0
    rw [hz, operatorTrace_zero]
  · rfl

/-- The part of an indexed family on which the full adelic centre acts by `Ω`. -/
abbrev kpTraceCentralIndex {J : Type} (hν : IsKPQuotientRightInvariant D σ ν)
    (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ) (X : J → Submodule ℂ H) :=
  {i : J // HasKPCentralAction ν hν Ω (X i)}

/-- Restrict an already isolated sum of compression traces to the same
central sector, independently of the test used to form the operator. -/
theorem kpDiscreteTraceWeight_hasSum_central {J : Type} {B : Set (Submodule ℂ H)}
    {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {T : H →L[ℂ] H}
    (hr : ∀ x, T x ∈ kpCentralEigenspace hν Ω) {X : J → Submodule ℂ H}
    (hx : ∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i)) {a q : ℂ}
    (hs : HasSum (fun i => q * kpDiscreteTraceWeight B T (X i)) a) :
    HasSum (fun i : kpTraceCentralIndex hν Ω X =>
      q * kpDiscreteTraceWeight B T (X i.val)) a := by
  refine (Subtype.val_injective.hasSum_iff ?_).mpr hs
  intro i hi
  by_contra hn
  exact hi ⟨⟨i, kpDiscreteTraceWeight_central hr (hx i) (right_ne_zero_of_mul hn)⟩, rfl⟩

end Support

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r)

section Local
variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D" => C.tameSplit v hv
local notation "Lift" => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e

/-- At fixed centre and tame parameter, any one occurrence lifting the given
linear representation suffices to identify the lift for another occurrence. -/
theorem globalLift_of_tameParameter {ϖ : Fvˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (hgen : HasKPStandardGenerators Fv r ϖ) :
    letI := C.topology
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
    letI := (D).t2Space
    letI := (D).locallyCompactSpace
    letI := (D).totallyDisconnectedSpace
    letI : MeasurableSpace (σ).Extension := borel _
    letI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure (σ).Extension) [μ.IsHaarMeasure]
      {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant _ _ ν) [IsFiniteMeasure ν]
      (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
      {X Y : Submodule ℂ (Lp ℂ 2 ν)},
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    HasKPCentralAction ν hν Ω X → HasKPCentralAction ν hν Ω Y →
    C.tameFixed v hv hν X →
    C.tameFixed v hv hν Y →
    C.tameParameter v hv hν μ ϖ X = C.tameParameter v hv hν μ ϖ Y →
    Lift ν hν S X → Lift ν hν S Y := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ hμ ν hν hfin Ω X Y hX hY hΩ hΩ' hx hy he
  rintro ⟨Wt, W, a, b, d, f, τt, τ, his, hc, D', ht, hl⟩
  have heq := C.isotypicCharacter_eq_of_tameParameter v hv hϖ hgen μ hν Ω hX hY hΩ hΩ' hx hy he
  have hl' := hl.change_split (D' := D) (kpLocalTopology_eq ht (C.isHomeomorph_twisted v D))
  obtain ⟨ha, _⟩ := hl'.2.2.2
  obtain ⟨U, _, _, ρ, hb, hi, hjs, _⟩ := C.exists_tameTraceModel v hv ν hν hfin Y hY
  rw [kpIsotypicCharacter_eq μ ha his hl'.1, kpIsotypicCharacter_eq μ hb hjs hi] at heq
  obtain ⟨u⟩ := CharacterSeparation.nonempty_equiv_of_distribution_eq μ ha hb hl'.1 hi heq
  exact ⟨Wt, W, a, b, d, f, τt, τ, hjs.of_precomp_equiv u, hc, D', ht, hl⟩

end Local
variable (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

/-- On the fixed-centre part of the isolated fibre it is enough to find a
single lifting summand at each outside place. The witnesses may vary with the place. -/
theorem globalLift_on_tameFiber (i : kpTraceLinearIndex r V)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    let _top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
    let G := fun w : W => ((σ₀) w).Extension
    let S₀ := fun w : W => C.tameSplit w.val (hv w)
    let _t : ∀ w, TopologicalSpace (G w) := fun w => (S₀ w).topology
    let _ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    ∀ (μt : ∀ w, Measure (G w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : W, IsUniformizingElement (ValuativeRel.valuation
      (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
    (∀ w : W, HasKPStandardGenerators (HeightOneSpectrum.adicAbv K w.val).Completion r (ϖ w)) →
    ∀ (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (B : Set (Submodule ℂ (Lp ℂ 2 ν))),
    let u := fun X : C.tameTraceIndex V hv hν B => fun w : W =>
      C.tameParameter w.val (hv w) hν (μt w) (ϖ w) X.val
    let J := kpTraceCentralIndex hν Ω (fun X : kpTraceFiber (kpTraceSatakeFamily u) i => X.val.val)
    let P := fun (w : W) (X : J) => IsKPFinitePlaceGlobalLift hζ w.val c C.hc C.ρ C.hJ C.s C.hs
      C.ε.val C.ε.property e ν hν S X.val.val.val
    (∀ w, ∃ X, P w X) → ∀ X w, P w X := by
  intro top ν hν hfin G S₀ t ms μt hμt ϖ hϖ hgen Ω B u J P h X w
  obtain ⟨Y, hY⟩ := h w
  have he (Z : J) := (kpTraceSatakeFamily.fiber_iff u i Z.val.val).mp Z.val.property
  obtain ⟨x, hx, hn, hf⟩ := X.val.val.property.2.2
  obtain ⟨y, hy, hn', hf'⟩ := Y.val.val.property.2.2
  exact C.globalLift_of_tameParameter e S w.val (hv w) (hϖ w) (hgen w) (μt w) hν Ω
    Y.val.val.property.2.1 X.val.val.property.2.1 Y.property X.property
    ⟨y, hy, hn', hf' w⟩ ⟨x, hx, hn, hf w⟩ (congrFun ((he Y).trans (he X).symm) w) hY

end KPTraceCoverData
end Langlands.KazhdanPatterson
