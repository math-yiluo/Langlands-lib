import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceExtraction

/-! # Auxiliary tests and coverage of the fixed-centre product trace -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis CharacterSeparation

/-- `a` and `b` are the source and spectral weights of auxiliary tests.
The main test `t₀` has the same nonzero weight on each surviving summand
as on the source. Any missed index in `J` can be detected with positive
real part by a test killing the source, without negative real parts elsewhere. -/
def SeparatesKPAuxiliaryTraces {T ι : Type} (a : T → ℂ) (b : T → ι → ℂ)
    (t₀ : T) (J : Set ι) : Prop :=
  a t₀ ≠ 0 ∧ (∀ i, b t₀ i ≠ 0 → b t₀ i = a t₀) ∧
  ∀ i ∈ J, b t₀ i = 0 → ∃ t, a t = 0 ∧ 0 < (b t i).re ∧ ∀ k, 0 ≤ (b t k).re

/-- The indicator of an auxiliary type has the required separation property
when the available tests range over all the labels. -/
theorem SeparatesKPAuxiliaryTraces.of_type_indicators {T ι : Type} [DecidableEq T]
    (t₀ : T) (label : ι → T) (J : Set ι) :
    SeparatesKPAuxiliaryTraces (fun t => if t = t₀ then 1 else 0)
      (fun t i => if t = label i then 1 else 0) t₀ J := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    by_cases h : t₀ = label i <;> simp [h] at hi ⊢
  · intro i _ hi
    have h : label i ≠ t₀ := fun he => by simp [he] at hi
    refine ⟨label i, by simp [h], by simp, fun k => ?_⟩
    by_cases hk : label i = label k <;> simp [hk]

section Selection

variable {T ι : Type} {a : T → ℂ} {b : T → ι → ℂ} {t₀ : T} {J : Set ι}
    {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}

/-- Compact open idempotents give nonnegative integral product traces
simultaneously, strictly positive on any one chosen summand. -/
theorem exists_kpPositiveProductTest (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (j : ι) (hi : ∀ v, (π j v).IsIrreducible) :
    ∃ (f : ∀ v, SchwartzBruhat (G v)) (m : ι → ℕ), 0 < m j ∧
      ∀ i, ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) = (m i : ℂ) := by
  have h (v : P) : ∃ (f : SchwartzBruhat (G v)) (m : ι → ℕ), m j ≠ 0 ∧
      ∀ i, Character.distribution (μ v) (π i v) (hπ i v) f = (m i : ℂ) := by
    have := nontrivial_of_isIrreducible (hi v)
    obtain ⟨x, hx⟩ := exists_ne (0 : U j v)
    obtain ⟨K, hK, hxK, _⟩ := exists_compactOpen_fixed (hπ j v).1 (hπ j v).1 x x
    refine ⟨Hecke.HeckeAlgebra.toTestFunction (μ v)
      (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra (μ v) K hK 1),
      fun i => Module.finrank ℂ (fixedVectors (π i v) K.toSubgroup), ?_, fun i => ?_⟩
    · have := (hπ j v).2 K
      have : Nontrivial (fixedVectors (π j v) K.toSubgroup) :=
        ⟨⟨⟨x, hxK⟩, 0, fun he => hx (congrArg Subtype.val he)⟩⟩
      exact Module.finrank_pos.ne'
    · have := (hπ i v).2 K
      rw [distribution_corner, map_one]
      exact LinearMap.trace_one ℂ _
  choose f m hm he using h
  refine ⟨f, fun i => ∏ v, m v i, Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    fun v _ => hm v), fun i => ?_⟩
  simp only [he, Nat.cast_prod]

/-- No index needed for coverage can be lost when applying the main test. -/
theorem SeparatesKPAuxiliaryTraces.survives (h : SeparatesKPAuxiliaryTraces a b t₀ J)
    {L : (∀ v, SchwartzBruhat (G v)) → ℂ}
    (hs : ∀ t (f : ∀ v, SchwartzBruhat (G v)), HasSum (fun i => b t i *
      ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)) (a t * L f))
    {j : ι} (hj : j ∈ J) (hi : ∀ v, (π j v).IsIrreducible) : b t₀ j ≠ 0 := by
  intro hz
  obtain ⟨t, ht, hp, hn⟩ := h.2.2 j hj hz
  obtain ⟨f, m, hm, he⟩ := exists_kpPositiveProductTest μ π hπ j hi
  have hs' : HasSum (fun i => (b t i).re * (m i : ℝ)) 0 := by
    have hh := hs t f
    simp only [he, ht, zero_mul] at hh
    simpa using Complex.hasSum_re hh
  exact (not_lt_of_ge (le_hasSum hs' j (fun i _ => mul_nonneg (hn i) (Nat.cast_nonneg _))))
    (mul_pos hp (by exact_mod_cast hm))

/-- Restrict to the nonzero weights and divide by the common source weight. -/
theorem SeparatesKPAuxiliaryTraces.normalize (h : SeparatesKPAuxiliaryTraces a b t₀ J)
    {x : ι → ℂ} {y : ℂ} (hs : HasSum (fun i => b t₀ i * x i) (a t₀ * y)) :
    HasSum (fun i : {i // b t₀ i ≠ 0} => x i.val) y := by
  let S := {i | b t₀ i ≠ 0}
  have he : Function.support (fun i => b t₀ i * x i) ⊆ S := by
    intro i hi hz
    exact hi (by simp [hz])
  have hs' := ((hasSum_subtype_iff_of_support_subset he).mpr hs).mul_left (a t₀)⁻¹
  rw [inv_mul_cancel_left₀ h.1] at hs'
  exact hs'.congr_fun fun i => by
    symm
    change (a t₀)⁻¹ * (b t₀ i.val * x i.val) = _
    rw [h.2.1 i.val i.property, inv_mul_cancel_left₀ h.1]

end Selection

open Filter MeasureTheory Langlands.Global HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}

/-- Auxiliary tests can be removed from a weighted identity while retaining
coverage of the competitors. The initial covering indices `J` may be a
proper subset of the spectral family. -/
theorem HasKPFixedCentreProductTrace.of_auxiliary_tests
    {R B : Submodule ℂ (Lp ℂ 2 ν) → Prop}
    {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {j : ∀ v, G v →* D.cocycle.Extension} {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    {τ : ∀ v, Representation ℂ (G v) (W v)} {hτ : ∀ v, IsAdmissible (τ v)}
    {ι T : Type} (X : ι → Submodule ℂ (Lp ℂ 2 ν))
    {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    {a : T → ℂ} {b : T → ι → ℂ} {t₀ : T} {J : Set ι}
    (h : SeparatesKPAuxiliaryTraces a b t₀ J)
    (hx : ∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i) ∧
      HasKPCentralAction ν hν Ω (X i) ∧ (b t₀ i ≠ 0 → R (X i)) ∧
      ∀ v, IsKPL2RightTranslationIsotypic ν hν (π i v) (j v) (X i) ∧ (π i v).IsIrreducible)
    (hs : ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y → HasKPCentralAction ν hν Ω Y →
      B Y → Y ≤ (⨆ i : J, X i.val).topologicalClosure)
    (ht : ∀ t (f : ∀ v, SchwartzBruhat (G v)), HasSum (fun i => b t i *
      ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))
      (a t * ∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v))) :
    HasKPFixedCentreProductTrace ν hν ε Ω R B j μ τ hτ := by
  let I := {i // b t₀ i ≠ 0}
  refine ⟨I, fun i => X i.val, fun i => U i.val, inferInstance, inferInstance,
    fun i => π i.val, fun i => hπ i.val, fun i => ⟨(hx i.val).1, (hx i.val).2.1,
      (hx i.val).2.2.1 i.property, (hx i.val).2.2.2⟩, ?_, ?_⟩
  · intro Y hy hz hb
    refine (hs Y hy hz hb).trans (Submodule.topologicalClosure_mono (iSup_le fun i => ?_))
    exact le_iSup (fun k : I => X k.val) ⟨i.val, h.survives ht i.property
      (fun v => ((hx i.val).2.2.2 v).2)⟩
  · intro f
    exact h.normalize (ht t₀ f)

end Langlands.KazhdanPatterson
