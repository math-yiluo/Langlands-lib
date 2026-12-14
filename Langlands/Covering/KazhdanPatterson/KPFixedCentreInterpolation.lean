import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePseudoTests

/-! # Replacing auxiliary tests on finite lists by regular elliptic tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands QuotientIntegration
open scoped Classical

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
    [m : MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    {I : Type} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i)} {ha : ∀ i, IsAdmissible (ρ i)}
    {μ : Measure (GeneralLinear r F)} [μ.IsHaarMeasure]

omit [CharZero F] [μ.IsHaarMeasure] in
/-- The nonelliptic vanishing condition of trace comparison includes all
compatible quotient measures. -/
theorem HasVanishingNonEllipticOrbitalIntegrals.compatible
    {f : GeneralLinear r F → ℂ} (h : HasVanishingNonEllipticOrbitalIntegrals f) :
    OrbitalIntegralsVanishOffElliptic μ f := by
  intro x hx hn μx _ _ ν hv
  exact h x hx hn ν hv.regular hv.right_invariant

set_option maxHeartbeats 1000000 in
/-- For any finite family of irreducible admissible representations, one
regular elliptic test simultaneously reproduces all traces of a test with
vanishing regular nonelliptic orbital integrals. -/
theorem exists_kpEllipticTest_sameTraces [Fintype I] (hr : 0 < r)
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i)) (ha : ∀ i, IsAdmissible (ρ i))
    (hi : ∀ i, (ρ i).IsIrreducible) {f : SchwartzBruhat (GeneralLinear r F)}
    (hf : HasVanishingNonEllipticOrbitalIntegrals f) :
    ∃ g : SchwartzBruhat (GeneralLinear r F), IsEllipticSupported g ∧
      ∀ i, Character.distribution μ (ρ i) (ha i) g = Character.distribution μ (ρ i) (ha i) f := by
  have hm : m = borel (GeneralLinear r F) := BorelSpace.measurable_eq
  subst m
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let E : Submodule ℂ (SchwartzBruhat (GeneralLinear r F)) :=
    { carrier := {g | IsEllipticSupported g}
      zero_mem' := isEllipticSupported_zero
      add_mem' := fun hx hy => IsEllipticSupported.add hx hy
      smul_mem' := fun c _ hx => IsEllipticSupported.const_mul hx c }
  let T : SchwartzBruhat (GeneralLinear r F) →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi fun i => Character.distribution μ (ρ i) (ha i)
  suffices T f ∈ E.map T by
    obtain ⟨g, hg, he⟩ := this
    exact ⟨g, hg, fun i => congrFun he i⟩
  by_contra hn
  obtain ⟨φ, hφf, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let a := fun i : I => φ fun j => if i = j then 1 else 0
  have ht (g : SchwartzBruhat (GeneralLinear r F)) :
      φ (T g) = ∑ i, a i * Character.distribution μ (ρ i) (ha i) g := by
    rw [LinearMap.pi_apply_eq_sum_univ φ (T g)]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]; rfl
  apply hφf
  rw [ht]
  refine ellipticTraceDetermination F r hr μ I W ρ ha hi a ?_ f hf.compatible
  intro g hg
  rw [← ht]
  have hmem : φ (T g) ∈ (E.map T).map φ := ⟨T g, ⟨g, hg, rfl⟩, rfl⟩
  rwa [hφ, Submodule.mem_bot] at hmem

/-- The traces of any one pseudo-coefficient can be reproduced on each
finite subfamily, even when the whole family is infinite. -/
theorem IsKPAuxiliaryPseudoFamily.elliptic_on_finset (hr : 0 < r)
    {χ : Subgroup.center (GeneralLinear r F) →* ℂˣ} {f : I → SchwartzBruhat (GeneralLinear r F)}
    (h : IsKPAuxiliaryPseudoFamily μ ρ ha χ f) (hi : ∀ i, (ρ i).IsIrreducible)
    (t : I) (S : Finset I) :
    ∃ g : SchwartzBruhat (GeneralLinear r F), IsEllipticSupported g ∧
      ∀ i ∈ S, Character.distribution μ (ρ i) (ha i) g =
        if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0 := by
  obtain ⟨g, hg, ht⟩ := exists_kpEllipticTest_sameTraces (I := S) hr μ (fun i => ρ i.1)
    (fun i => ha i.1) (fun i => hi i.1) (h.1 t).2
  exact ⟨g, hg, fun i hS => (ht ⟨i, hS⟩).trans (h.2 t i)⟩

/-- The nonzero weights involve only finitely many local representations
up to equivalence. There may be infinitely many copies of each. -/
def HasFiniteKPTraceTypes {J : Type} (ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i))
    (k : J → I) (a : J → ℂ) : Prop :=
  ∃ S : Finset I, ∀ j, a j ≠ 0 → ∃ i ∈ S, Nonempty ((ρ (k j)).Equiv (ρ i))

/-- A trace sum on an arbitrary family extends from elliptic-supported tests
when, for the fixed coefficients, only finitely many representation types
carry nonzero weight. The source `s` is included in the family. -/
theorem hasSum_of_kpEllipticTests (hr : 0 < r) (hi : ∀ i, (ρ i).IsIrreducible)
    {J : Type} (k : J → I) (s : I) (a : J → ℂ) (b : ℂ)
    (hfin : HasFiniteKPTraceTypes ρ k a)
    (ht : ∀ g : SchwartzBruhat (GeneralLinear r F), IsEllipticSupported g →
      HasSum (fun j => a j * Character.distribution μ (ρ (k j)) (ha (k j)) g)
        (b * Character.distribution μ (ρ s) (ha s) g))
    {f : SchwartzBruhat (GeneralLinear r F)} (hf : HasVanishingNonEllipticOrbitalIntegrals f) :
    HasSum (fun j => a j * Character.distribution μ (ρ (k j)) (ha (k j)) f)
      (b * Character.distribution μ (ρ s) (ha s) f) := by
  obtain ⟨S, hS⟩ := hfin
  let T := insert s S
  obtain ⟨g, hg, he⟩ := exists_kpEllipticTest_sameTraces (I := T) hr μ (fun i => ρ i.1)
    (fun i => ha i.1) (fun i => hi i.1) hf
  have hs : Character.distribution μ (ρ s) (ha s) g = Character.distribution μ (ρ s) (ha s) f :=
    he ⟨s, Finset.mem_insert_self _ _⟩
  rw [← hs]
  refine (ht g hg).congr_fun ?_
  intro j
  by_cases hj : a j = 0
  · simp [hj]
  obtain ⟨i, hmem, ⟨u⟩⟩ := hS j hj
  rw [Character.distribution_eq_of_equiv μ (ha (k j)) (ha i) u]
  exact congrArg (a j * ·) (he ⟨i, Finset.mem_insert_of_mem hmem⟩).symm

end Langlands.KazhdanPatterson
