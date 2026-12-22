import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.Representation.Aubert.Twisted.IndexTwoCharacter
import Langlands.Representation.Aubert.Twisted.IndexTwoTerminal

/-! # Characters of an index-two extension on the two cosets -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Aubert.Twisted

open CategoryTheory Langlands.Aubert.General BaseChange MeasureTheory HarmonicAnalysis

universe uX uV uK uI

section Congr

variable {K : Type uK} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [T2Space K] [LocallyCompactSpace K]
  [TotallyDisconnectedSpace K] (κ : Measure K) [κ.IsHaarMeasure]

/-- Twisted distributions of equal representations agree. -/
theorem twistedDistribution_congr {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ ρ' : Representation ℂ K V} (hρ : IsAdmissible ρ) (hρ' : IsAdmissible ρ') (e : ρ = ρ')
    (T : Module.End ℂ V) :
    twistedDistribution κ ρ hρ T = twistedDistribution κ ρ' hρ' T := by
  subst e
  rfl

/-- Characters of equal representations agree. -/
theorem character_congr {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ ρ' : Representation ℂ K V} (hρ : IsAdmissible ρ) (hρ' : IsAdmissible ρ') (e : ρ = ρ') :
    Character.distribution κ ρ hρ = Character.distribution κ ρ' hρ' := by
  subst e
  rfl

end Congr

section Quotient

variable {X : Type uX} [Group X] {H : Subgroup X}

/-- On `H`, a power of the quotient character is trivial. -/
theorem twist_comp_subtype (D : IndexTwo H) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ X V) (n : ℕ) :
    (Langlands.twist (D.character ^ n) σ).comp H.subtype = σ.comp H.subtype := by
  refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
  change (((D.character ^ n) (g : X) : ℂˣ) : ℂ) • σ g v = σ g v
  rw [MonoidHom.pow_apply, D.character_of_mem g.2, one_pow, Units.val_one, one_smul]

theorem twist_epsilon (D : IndexTwo H) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ X V) (n : ℕ) :
    Langlands.twist (D.character ^ n) σ D.ε = ((-1 : ℂ) ^ n) • σ D.ε := by
  change (((D.character ^ n) D.ε : ℂˣ) : ℂ) • σ D.ε = _
  rw [MonoidHom.pow_apply, D.character_of_not_mem D.not_mem]
  simp

end Quotient

section Cosets

variable {X : Type uX} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  {H : Subgroup X} (hH : IsOpen (H : Set X))

/-- The restriction of a test function on `X` to the open subgroup `H`. -/
def innerRestriction : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat H :=
  SchwartzBruhat.restrictClosed (H.isClosed_of_isOpen hH)

omit [T2Space X] in
theorem innerRestriction_apply (f : SchwartzBruhat X) (g : H) :
    innerRestriction hH f g = f g := rfl

/-- The test function `g ↦ f (ε g)` on `H`: the restriction to `H` of the left translate
of `f` by `ε⁻¹`. -/
def outerRestriction (D : IndexTwo H) : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat H :=
  innerRestriction hH ∘ₗ (Hecke.TestFunction.leftTranslate D.ε).symm.toLinearMap

omit [T2Space X] in
theorem outerRestriction_apply (D : IndexTwo H) (f : SchwartzBruhat X) (g : H) :
    outerRestriction hH D f g = f (D.ε * g) := by
  change f (D.ε⁻¹⁻¹ * g) = f (D.ε * g)
  rw [inv_inv]

/-- A test vanishing off `H` is the extension by zero of its restriction. -/
theorem cosetTest_innerRestriction (f : SchwartzBruhat X) (hf : ∀ y, y ∉ H → f y = 0) :
    Langlands.Endoscopy.Tempered.cosetTest H hH 1 (innerRestriction hH f) = f := by
  apply Hecke.TestFunction.ext
  intro y
  change SchwartzBruhat.extendZero hH (innerRestriction hH f) (1⁻¹ * y) = f y
  rw [inv_one, one_mul]
  by_cases hy : y ∈ (H : Set X)
  · exact SchwartzBruhat.extendZero_apply_of_mem hH _ hy
  · rw [SchwartzBruhat.extendZero_apply_of_not_mem hH _ hy]
    exact (hf y hy).symm

/-- A test vanishing on `H` is the translate by `ε` of the extension by zero of its
outer restriction. -/
theorem cosetTest_outerRestriction (D : IndexTwo H) (f : SchwartzBruhat X)
    (hf : ∀ y, y ∈ H → f y = 0) :
    Langlands.Endoscopy.Tempered.cosetTest H hH D.ε (outerRestriction hH D f) = f := by
  let t := Hecke.TestFunction.leftTranslate D.ε
  have he : SchwartzBruhat.extendZero hH (outerRestriction hH D f) = t.symm f := by
    apply Hecke.TestFunction.ext
    intro y
    by_cases hy : y ∈ (H : Set X)
    · exact SchwartzBruhat.extendZero_apply_of_mem hH _ hy
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem hH _ hy]
      change 0 = f (D.ε⁻¹⁻¹ * y)
      rw [inv_inv]
      exact (hf _ ((D.mul_mem_iff D.ε y).mpr (iff_of_false D.not_mem hy))).symm
  change t (SchwartzBruhat.extendZero hH (outerRestriction hH D f)) = f
  rw [he, LinearEquiv.apply_symm_apply]

variable [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
  (hν : ν = μ.comap ((↑) : H → X))

include hν in
/-- On tests vanishing off `H`, the character of a representation of `X` is the character
of its restriction to `H`. -/
theorem character_of_vanish_off {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ X V) (ha : IsAdmissible σ) (hb : IsAdmissible (σ.comp H.subtype))
    (f : SchwartzBruhat X) (hf : ∀ y, y ∉ H → f y = 0) :
    Character.distribution μ σ ha f =
      Character.distribution ν (σ.comp H.subtype) hb (innerRestriction hH f) := by
  have hc := Langlands.Endoscopy.Tempered.cosetRestriction H hH μ ν hν σ ha hb 1 1 (innerRestriction hH f)
  have hT : (1 : Module.End ℂ V) ∘ₗ σ 1 = 1 := LinearMap.ext fun v => by
    rw [map_one]
    rfl
  rw [cosetTest_innerRestriction hH f hf, hT, twistedDistribution_one,
    twistedDistribution_one] at hc
  exact hc

include hν in
/-- On tests vanishing on `H`, the character of a representation `σ` of `X` is the twisted
character of its restriction to `H`, twisted by `σ ε`, at the outer restriction. -/
theorem character_of_vanish_on (D : IndexTwo H) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ X V) (ha : IsAdmissible σ) (hb : IsAdmissible (σ.comp H.subtype))
    (f : SchwartzBruhat X) (hf : ∀ y, y ∈ H → f y = 0) :
    Character.distribution μ σ ha f =
      twistedDistribution ν (σ.comp H.subtype) hb (σ D.ε) (outerRestriction hH D f) := by
  have hc := Langlands.Endoscopy.Tempered.cosetRestriction H hH μ ν hν σ ha hb D.ε 1 (outerRestriction hH D f)
  have hT : (1 : Module.End ℂ V) ∘ₗ σ D.ε = σ D.ε := LinearMap.ext fun _ => rfl
  rw [cosetTest_outerRestriction hH D f hf, hT, twistedDistribution_one] at hc
  exact hc

include hH hν in
/-- Twisting by a power of the quotient character does not change the character on tests
vanishing off `H`. -/
theorem character_twist_of_vanish_off (D : IndexTwo H) {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ X V) (n : ℕ) (ha : IsAdmissible σ)
    (ha' : IsAdmissible (Langlands.twist (D.character ^ n) σ))
    (hb : IsAdmissible (σ.comp H.subtype)) (f : SchwartzBruhat X) (hf : ∀ y, y ∉ H → f y = 0) :
    Character.distribution μ (Langlands.twist (D.character ^ n) σ) ha' f =
      Character.distribution μ σ ha f := by
  have hb' : IsAdmissible ((Langlands.twist (D.character ^ n) σ).comp H.subtype) := by
    rw [twist_comp_subtype D σ n]
    exact hb
  rw [character_of_vanish_off hH μ ν hν _ ha' hb' f hf, character_of_vanish_off hH μ ν hν σ ha hb f hf,
    character_congr ν hb' hb (twist_comp_subtype D σ n)]

include hH hν in
/-- Twisting by the `n`-th power of the quotient character multiplies the character by
`(-1)^n` on tests vanishing on `H`. -/
theorem character_twist_of_vanish_on (D : IndexTwo H) {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ X V) (n : ℕ) (ha : IsAdmissible σ)
    (ha' : IsAdmissible (Langlands.twist (D.character ^ n) σ))
    (hb : IsAdmissible (σ.comp H.subtype)) (f : SchwartzBruhat X) (hf : ∀ y, y ∈ H → f y = 0) :
    Character.distribution μ (Langlands.twist (D.character ^ n) σ) ha' f =
      (-1 : ℂ) ^ n * Character.distribution μ σ ha f := by
  have hb' : IsAdmissible ((Langlands.twist (D.character ^ n) σ).comp H.subtype) := by
    rw [twist_comp_subtype D σ n]
    exact hb
  rw [character_of_vanish_on hH μ ν hν D _ ha' hb' f hf, character_of_vanish_on hH μ ν hν D σ ha hb f hf,
    twist_epsilon D σ n, twistedDistribution_congr ν hb' hb (twist_comp_subtype D σ n),
    twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul]

end Cosets

section Terminal

variable {ι : Type uI} [Fintype ι] [LinearOrder ι]
variable {X : Type uX} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {H : Subgroup X} (D : IndexTwo H) (hH : IsOpen (H : Set X))
  [LocallyCompactSpace H] [NonarchimedeanGroup H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure X) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
  (hν : ν = μ.comap ((↑) : H → X))
variable {P M U : Finset ι → Subgroup H}
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set H))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable (F : FamilyTwist P M U) (hF : ∀ g, F.θ g = D.conjugation g)
  (ha : Function.Involutive F.a)
variable (A : SmoothRep.{0, uX, max uX uV} ℂ H) (E : A →ₗ[ℂ] A)
  (hE : ∀ (g : H) (v : A), E (A.representation g v) = A.representation (F.θ g) (E v))
  (hEE : ∀ v, E (E v) = v)

omit [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace H] [BorelSpace H] in
/-- The restriction to `H` of the action of `X` on the terminal cokernel is the action
of `H`. -/
theorem terminalExtension_comp_subtype (m : ℕ) :
    (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m).comp H.subtype =
      Complex.terminalRepresentation P M U h hclosed hδ hP hU A m :=
  D.extend_comp_subtype _ _ _ _

include hν in
/-- **Inner character formula.** On tests vanishing off `H`, the alternating sum of the
characters of the terms, evaluated at the restriction to `H`, is `(-1)^m` times the
character of `X` on the terminal cokernel in degree `m`. -/
theorem terminalExtension_inner
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (m : ℕ) (hexact : ∀ k < m,
      LinearMap.ker (Complex.differential P M U h hclosed hδ hP hU A k).toLinearMap =
        Complex.boundary P M U h hclosed hδ hP hU A k)
    (hvanish : ∀ s : Finset ι, m < s.card → Subsingleton (Complex.Term P M U h hclosed A s))
    (hterm : IsAdmissible (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m))
    (hX : IsAdmissible (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m))
    (f : SchwartzBruhat X) (hf : ∀ y, y ∉ H → f y = 0) :
    ∑ s : Finset ι, (-1 : ℂ) ^ s.card * Character.distribution ν
        (Complex.termRepresentation P M U h hclosed A s) (termAdmissible hadm s)
        (innerRestriction hH f) =
      (-1 : ℂ) ^ m * Character.distribution μ
        (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m) hX f := by
  have hb : IsAdmissible
      ((terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m).comp H.subtype) := by
    rw [terminalExtension_comp_subtype]
    exact hterm
  rw [inner_identity h hclosed hδ hP hU A ν hadm m hexact hvanish hterm,
    character_of_vanish_off hH μ ν hν _ hX hb f hf,
    character_congr ν hb hterm (terminalExtension_comp_subtype D h hclosed hδ hP hU F hF ha A E hE hEE m)]

include hν in
/-- **Outer character formula.** On tests vanishing on `H`, the sum over the `F.a`-stable
subsets `s` of `(-1)` to the number of orbits on `s` times the natural twisted trace of
the term, evaluated at the outer restriction, is `(-1)^m` times the character of `X` on
the terminal cokernel in degree `m`. -/
theorem terminalExtension_outer
    (hadm : ∀ k, IsAdmissible (Complex.degreeRepresentation P M U h hclosed A k))
    (m : ℕ) (hexact : ∀ k < m,
      LinearMap.ker (Complex.differential P M U h hclosed hδ hP hU A k).toLinearMap =
        Complex.boundary P M U h hclosed hδ hP hU A k)
    (hvanish : ∀ s : Finset ι, m < s.card → Subsingleton (Complex.Term P M U h hclosed A s))
    (hterm : IsAdmissible (Complex.terminalRepresentation P M U h hclosed hδ hP hU A m))
    (hX : IsAdmissible (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m))
    (f : SchwartzBruhat X) (hf : ∀ y, y ∈ H → f y = 0) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map F.a.toEmbedding = s),
        (-1 : ℂ) ^ orbitCount F.a s *
          naturalTrace h hclosed ν F E hE hadm s (outerRestriction hH D f) =
      (-1 : ℂ) ^ m * Character.distribution μ
        (terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m) hX f := by
  have hb : IsAdmissible
      ((terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m).comp H.subtype) := by
    rw [terminalExtension_comp_subtype]
    exact hterm
  have hε : terminalExtension D h hclosed hδ hP hU F hF ha A E hE hEE m D.ε =
      terminalTwist h hclosed hδ hP hU F A A E hE m :=
    LinearMap.ext (terminalExtension_epsilon D h hclosed hδ hP hU F hF ha A E hE hEE m)
  rw [outer_identity h hclosed hδ hP hU A ν F ha E hE hadm m hexact hvanish hterm,
    character_of_vanish_on hH μ ν hν D _ hX hb f hf, hε,
    twistedDistribution_congr ν hb hterm
      (terminalExtension_comp_subtype D h hclosed hδ hP hU F hF ha A E hE hEE m)]

end Terminal

end Langlands.Aubert.Twisted
