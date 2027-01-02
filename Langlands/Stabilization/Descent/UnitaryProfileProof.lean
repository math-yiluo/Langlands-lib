import Langlands.Stabilization.Descent.UnitaryDescent
import Langlands.Stabilization.Descent.UnitaryRationalFibreProof
import Langlands.Stabilization.Descent.DescentDoubleClassesProof
import Langlands.Stabilization.Descent.DescentSelectionProof
import Langlands.Stabilization.Descent.DescentRepresentativesProof

/-! # Localization and rational return at the unitary identity -/

namespace Langlands.Stabilization.Descent

open Filter Global Endoscopy.TwistedConjugacy UnitaryOrbit

/-- Restrict an existing family to a profile. On the coset space of the descent
subgroup, the family itself supplies the finite orbit cover. -/
private theorem DescentPlaces.Represents.bijOn_fibre {F : Type} [Field F] [NumberField F]
    {P : DescentPlaces F} {V : Finset (Place F)} {R : Finset P.D.Y} (hR : P.Represents V R)
    (x : P.Profile V) : Set.BijOn P.D.doubleClass {y | y ∈ R ∧ P.profile V y = x}
      (P.D.doubleClass '' P.fibre V x) := by
  let η := ((1 : P.G) : P.G ⧸ P.D.j.range)
  have hs : MulAction.stabilizer P.G η = P.D.j.range := MulAction.stabilizer_quotient _
  have hi : (P.D.j.range.subgroupOf (MulAction.stabilizer P.G η)).FiniteIndex := by
    rw [hs, Subgroup.subgroupOf_self]
    infer_instance
  have cover : ∀ y ∈ P.outside V, ∃ z ∈ R, ∃ g ∈ fixedGroup P.Γ P.G,
      y.val⁻¹ • η = g • (z.val⁻¹ • η) := by
    intro y hy
    obtain ⟨z, hz, he⟩ := hR.2.surjOn ⟨y, hy, rfl⟩
    obtain ⟨a, ha, g, hg, e⟩ := DoubleCoset.eq.mp he.symm
    refine ⟨z, hz, g, hg, ?_⟩
    have ha' := MulAction.mem_stabilizer_iff.mp (hs.ge (P.D.j.range.inv_mem ha))
    rw [e, mul_inv_rev, mul_inv_rev, mul_smul, smul_inv_smul, mul_smul, ha']
  have reps := descentRepresentatives P V _ η hs.ge hi ⟨R, cover⟩
  exact (reps.2.2.2 R hR).1 x

open scoped CategoryTheory.MonObj in
/-- The global identity lifts its local profile, with one rationally returning
representative and a separate criterion for relevance. -/
theorem unitaryProfile : UnitaryProfileStatement := by
  classical
  intro C U hU P b
  have sel := descentSelection P.Γ P.I P.G P.D (Place ℚ) P.Δ P.J P.H P.E P.r P.K
  have loc (v : Place ℚ) : (P.r v).localize b = (P.E v).base :=
    Subtype.ext (map_one (P.r v).g)
  refine ⟨?_, fun v => ⟨loc v, (sel.1 v b).trans (congrArg _ (loc v))⟩, ?_⟩
  · rw [← (descentDoubleClasses P.Γ P.I P.G P.D).2.2.1]
    exact ⟨b, rfl⟩
  have bad := eventually_cofinite.mp hU
  filter_upwards [eventually_ge_atTop bad.toFinset] with V hV
  have level (v : Place ℚ) (hv : v ∉ V) : (P.r v).localize b ∈ P.K v := by
    have hu : 1 ∈ U v := Classical.byContradiction fun h => hv (hV (bad.mem_toFinset.mpr h))
    rw [loc v]
    change (1 : PlaceDescent.points C.G v)⁻¹ * PlaceDescent.localMap C.θ.hom v 1 ∈ U v
    rwa [inv_one, map_one, one_mul]
  have hb : b ∈ P.fibre V (P.profile V b) := by
    refine ⟨fun v hv => (sel.2.1 v b).mpr ?_, rfl⟩
    exact ⟨_, level v hv, (sel.1 v b).symm⟩
  refine ⟨hb, ?_, ?_⟩
  · intro R hR
    have ret := C.returns_iff_doubleClass C.inclusion C.geomStable_eq_full
    obtain ⟨y, ⟨hy, hp⟩, he⟩ := (hR.bijOn_fibre (P.profile V b)).surjOn ⟨b, hb, rfl⟩
    refine ⟨⟨y, hy⟩, ⟨(ret y).mpr he, hR.1 hy, hp⟩, ?_⟩
    rintro ⟨z, hz⟩ ⟨hr, _⟩
    exact Subtype.ext (hR.2.injOn hz hy (((ret z).mp hr).trans he.symm))
  · intro B hB
    refine ⟨fun h v => h v.val, fun h v => ?_⟩
    by_cases hv : v ∈ V
    · exact h ⟨v, hv⟩
    · exact hB v hv _ (level v hv)

end Langlands.Stabilization.Descent
