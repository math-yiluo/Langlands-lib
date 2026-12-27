import Langlands.Stabilization.Geometric.Descent.InnerGerms
import Langlands.Stabilization.Geometric.Descent.MeasureMatching

/-! # Ordinary Jordan labels when the local rational component group is trivial -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport

private theorem mean_one {C V : Type*} [Group C] [Finite C] [AddCommGroup V] [Module ℂ V]
    (hs : Subsingleton C) (v : C → V) : componentMean v = v 1 := by
  let := Fintype.ofFinite C
  have he : (Finset.univ : Finset C) = {1} := by
    ext i
    simp [hs.elim i 1]
  simp only [componentMean, Fintype.card, he, Finset.card_singleton, Nat.cast_one, inv_one,
    Finset.sum_singleton, one_smul]

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    (R : J.GermTransport A D .ordinary) (hs : Subsingleton (LocalRationalComponents x))

include hs in
theorem agrees_of_subsingleton (a : ↥(D.ΓunipAt k)) :
    AgreesOn (J.Matches A D .ordinary) (R.ordinary a) (D.invariant a.val) := by
  rintro f t ⟨v, hv, he⟩
  change d.RationalMean t v at hv
  obtain ⟨u, rfl, hu⟩ := hv
  obtain ⟨l, hl, ht⟩ := hu 1
  unfold ordinary
  rw [R.transport_eval _ he, mean_one hs]
  exact (R.inner (l := l) hl a ht).symm

include hs in
theorem injective_of_subsingleton : Function.Injective R.ordinary := by
  intro a b he
  have ha := R.agrees_of_subsingleton hs a
  rw [he] at ha
  exact (D.invariantUnipAt k).injective (ha.unique (R.agrees_of_subsingleton hs b) R.lift)

variable {w : χ.Part S} (hB : R.BasisOn (J.ordinaryFamily A w))

private def transportRange : ↥(Set.range R.ordinary) ≃ ↥(Set.range (J.ordinaryFamily A w)) :=
  Equiv.subtypeEquivRight fun _ => by
    rw [← R.transported_ordinary, hB.range_eq (J.independent_ordinaryFamily A w)]

/-- Use unipotent labels directly. Only the pullbacks already occurring in
the germ matching relation are needed for this correspondence. -/
def neutralLabels : ↥(D.ΓunipAt k) ≃ ↥(J.OrdinaryLabels A w) :=
  (Equiv.ofInjective R.ordinary (R.injective_of_subsingleton hs)).trans
    ((R.transportRange hB).trans
        (Equiv.ofInjective _ (J.independent_ordinaryFamily A w).injective).symm)

theorem neutralLabels_apply (a : ↥(D.ΓunipAt k)) :
    J.ordinaryFamily A w (R.neutralLabels hs hB a) = R.ordinary a := by
  let e := Equiv.ofInjective _ (J.independent_ordinaryFamily A w).injective
  let t := R.transportRange hB
  exact congrArg Subtype.val (e.apply_symm_apply (t ⟨R.ordinary a, Set.mem_range_self _⟩))

theorem neutralLabels_iff (a : ↥(D.ΓunipAt k)) (i : ↥(J.OrdinaryLabels A w)) :
    R.neutralLabels hs hB a = i ↔
      AgreesOn (J.Matches A D .ordinary) (J.ordinaryFamily A w i) (D.invariant a.val) := by
  have ha := R.agrees_of_subsingleton hs a
  rw [← R.neutralLabels_apply hs hB] at ha
  constructor
  · rintro rfl
    exact ha
  · intro hi
    exact (J.independent_ordinaryFamily A w).injective (ha.unique_ambient hi R.descend)

theorem neutralLabels_eq (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    (a : ↥(D.ΓunipAt k)) :
    R.neutralLabels hs hB a =
      R.ordinaryLabelsEquiv h hB ⟨d.invariantOrbit D a, Set.mem_range_self _⟩ :=
  (J.independent_ordinaryFamily A w).injective
    ((R.neutralLabels_apply hs hB a).trans (R.ordinaryLabelsEquiv_apply h hB a).symm)

attribute [local instance] GeometricTests.partTopology

variable {p : RationalOrbit χ S} {b : RationalOrbit ζ S}
    {m : OrbitalLift.QuotientMeasure p.heightPoint} {n : OrbitalLift.QuotientMeasure b.heightPoint}
    {c r : ℂˣ} {a : ↥(D.ΓunipAt k)}

/-- A singular comparison determines both the preimage label and the
measure scale, without requiring pullback of every test by every lift. -/
theorem matchesMeasure_neutral_iff
    (hB : R.BasisOn (J.ordinaryFamily A (A.orbital p.orbitalClass).1))
    (hm : p.HasOrbitalRatio A m c) (hn : b.HasOrbitalRatio D n r)
    (ha : D.orbital b.orbitalClass = a.val)
    (hi : (A.orbital p.orbitalClass).2 ∈
      J.OrdinaryLabels A (A.orbital p.orbitalClass).1) (z : ℂˣ) :
    R.MatchesMeasure m n z ↔ R.neutralLabels hs hB a = ⟨_, hi⟩ ∧ c = z * r := by
  rw [R.matchesMeasure_iff_smul hm hn ha, ← R.neutralLabels_apply hs hB a]
  let w := (A.orbital p.orbitalClass).1
  let i : ↥(J.OrdinaryLabels A w) := ⟨_, hi⟩
  let v := J.ordinaryFamily A w
  change (c : ℂ) • v i = ((z * r : ℂˣ) : ℂ) • v (R.neutralLabels hs hB a) ↔
    R.neutralLabels hs hB a = i ∧ c = z * r
  constructor
  · intro he
    have heq : Finsupp.single i (c : ℂ) =
        Finsupp.single (R.neutralLabels hs hB a) ((z * r : ℂˣ) : ℂ) :=
      J.independent_ordinaryFamily A w (by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum_single_index, zero_smul] using he)
    rcases (Finsupp.single_eq_single_iff ..).mp heq with ⟨h, h'⟩ | ⟨h, _⟩
    · exact ⟨h.symm, Units.ext h'⟩
    · exact (c.ne_zero h).elim
  · rintro ⟨he, hc⟩
    rw [he, hc]

end Langlands.Stabilization.Geometric.Descent.JordanSlice.GermTransport
