import Langlands.Covering.KazhdanPatterson.KPFixedCentreFamily
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceExtraction

/-! # Multiplicity one from the source row of the auxiliary comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis MeasureTheory Langlands.Global HarmonicAnalysis
open scoped _root_.InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

section Comparison

variable {ι : Type} {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]

/-- The normalized source row alone. Only the summands satisfying `R`
contribute to the comparison. -/
def HasKPSourceRow (R : ι → Prop) (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (τ : ∀ v, Representation ℂ (G v) (W v)) (hτ : ∀ v, IsAdmissible (τ v)) : Prop :=
  ∀ f : ∀ v, SchwartzBruhat (G v), HasSum (fun i => (if R i then (1 : ℂ) else 0) *
    ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))
    (∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v))

/-- There is exactly one selected index, and its free local components
are equivalent to the targets. No comparison for the other rows is used. -/
theorem HasKPSourceRow.single {R : ι → Prop}
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}
    {τ : ∀ v, Representation ℂ (G v) (W v)} {hτ : ∀ v, IsAdmissible (τ v)}
    (h : HasKPSourceRow R μ π hπ τ hτ) (hi : ∀ v, (τ v).IsIrreducible)
    (hj : ∀ i v, (π i v).IsIrreducible) :
    ∃ i, R i ∧ (∀ j, R j → j = i) ∧ ∀ v, Nonempty ((π i v).Equiv (τ v)) := by
  have hs (f : ∀ v, SchwartzBruhat (G v)) :
      HasSum (fun i : {i // R i} => ∏ v, Character.distribution (μ v) (π i.val v) (hπ i.val v) (f v))
        (∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v)) := by
    have he : Function.support (fun i => (if R i then (1 : ℂ) else 0) *
        ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)) ⊆ {i | R i} := by
      intro i hi'
      by_contra hn
      exact hi' (by simp [show ¬ R i from hn])
    exact ((hasSum_subtype_iff_of_support_subset he).mpr (h f)).congr_fun fun i => by
      symm
      change (if R i.val then (1 : ℂ) else 0) * _ = _
      rw [ite_eq_left (show R i.val from i.property), one_mul]
  obtain ⟨i, hsingle, he⟩ := Character.productTraceMultiplicityOne P G μ W τ hτ {i // R i}
    (fun i => U i.val) (fun i => π i.val) (fun i => hπ i.val) hi (fun i => hj i.val) hs
  exact ⟨i.val, i.property, fun j hr => congrArg Subtype.val (hsingle ⟨j, hr⟩), he⟩

end Comparison

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {ε : A →* ℂˣ}
local notation "H" => Lp ℂ 2 ν

/-- If only one member of a spanning orthogonal family has a specified
unitary-invariant property, it is the only discrete subspace in that part
of the spectrum with this property, including subspaces outside the family. -/
theorem IsKPDiscreteFamily.eq_of_single {B R : Submodule ℂ H → Prop}
    {F : Set (Submodule ℂ H)} (hF : IsKPDiscreteFamily hν ε B F)
    (hr : ∀ X Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y →
      IsKPL2UnitarilyEquivalent ν hν X Y → R Y → R X)
    (i : F) (hs : ∀ j : F, R j.val → j = i) (Y : Submodule ℂ H)
    (hy : IsKPDiscreteAutomorphicRepresentation ν hν ε Y) (hb : B Y) (hR : R Y) : Y = i.val := by
  have hx := (hF.1 i.val i.property).1
  have ho (j : F) (hne : j ≠ i) : Y ⟂ j.val := by
    by_contra hn
    have hnorm : ∀ g (x : H), ‖kpL2RightAction ν hν g x‖ = ‖x‖ :=
      fun g x => (kpL2RightTranslate ν hν g).norm_map x
    obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_inner_ne_zero
      (kpL2RightAction ν hν) hnorm hy.2 (hF.1 j.val j.property).1.2
      (1 : H →L[ℂ] H) 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by
        by_contra! h
        apply hn
        exact fun y hy' => (Submodule.mem_orthogonal' j.val y).mpr fun x hx' => h y hy' x hx')
    exact hne (hs j (hr j.val Y hy ⟨u, hu⟩ hR))
  have hle : Y ≤ i.val := by
    let : CompleteSpace i.val := hx.2.1.completeSpace_coe
    intro y hy'
    have hp := i.val.starProjection_apply_mem y
    have hperp : y - i.val.starProjection y ∈ (sSup F).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, sSup_eq_iSup', ← Submodule.iInf_orthogonal]
      refine (Submodule.mem_iInf _).mpr fun j => ?_
      by_cases he : j = i
      · subst j
        exact i.val.sub_starProjection_mem_orthogonal y
      exact j.valᗮ.sub_mem ((ho j he).le hy')
        ((hF.2.1 i.property j.property (fun e => he (Subtype.ext e.symm))).le hp)
    have hin : y - i.val.starProjection y ∈ (sSup F).topologicalClosure ⊓ (sSup F).topologicalClosureᗮ :=
      ⟨Submodule.sub_mem _ (hF.2.2 Y hy hb hy') (Submodule.le_topologicalClosure _ (le_sSup i.property hp)),
        hperp⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hin
    rw [hin]
    exact hp
  exact (hx.2.2.2.2 Y hle hy.2.1 hy.2.2.2.1).resolve_left hy.2.2.1

end Langlands.KazhdanPatterson
