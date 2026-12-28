import Langlands.Stabilization.Geometric.Descent.StablePeriodSum

/-! # Expanding a stable period row at individual bounded classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.StableSum.PlainOrbits.Test

open CentralPeriod

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A} {Y : StableSum W C B} {O : Y.PlainOrbits}
    {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {g : T.space} (L : O.Test V g) (d : B.Fibre) (hd : (Y.rep d).indicator ≠ 0)

/-- The two inner coordinates before the sum over unipotent labels. -/
abbrev Entry := B.quotient.boundedClasses S (L.x d hd) × ↥(O.orbit d hd).labels

/-- Choose one translating unit at each geometric class in the bounded fibre. -/
structure Section where
  unit : B.quotient.boundedClasses S (L.x d hd) → (B.period hK hu).units
  represents : ∀ c, B.quotient.unitClass T.arch hK
    ((G.boundedOutside_iff B.i).mp (L.lift d hd).2) (unit c) = c

theorem section_nonempty (hsc : G.toMultipleGroup.SimplyConnectedDerived) :
    Nonempty (L.Section d hd) := by
  have hs := (q.toCentralExtension.semisimple_map_iff B.i (L.x d hd)).mp
    ((L.lift d hd).1.symm ▸ (Y.rep d).matchesAt.1)
  have hc := (semisimpleCentralizer F _ (G.component B.i).reductive (L.x d hd)
    (((G.component B.i).semisimple_iff _).mp hs)).2 (hsc B.i)
  have h := B.quotient.unitClass_surjective T.arch hK
    ((G.boundedOutside_iff B.i).mp (L.lift d hd).2) hc
  exact ⟨⟨fun c => (h c).choose, fun c => (h c).choose_spec⟩⟩

variable {L d hd} (σ : L.Section d hd) (R : QuotientChoices Q) (z : normOne q.globalKernel S)

/-- The translated test value includes the central character. -/
def Section.testValue (b : L.Entry d hd) : ℂ :=
  (L.expansion d hd).u b.2 ((B.period hK hu).diagonal (σ.unit b.1) * z)

def Section.value (b : L.Entry d hd) : ℂ :=
  (Y.rep d).indicator * R.ratio (Y.rep d).sectionAt *
    ((O.orbit d hd).coefficient b.2 * σ.testValue z b)

/-- Summing the unipotent labels removes all dependence on the choice of unit. -/
theorem Section.sum_value (c : B.quotient.boundedClasses S (L.x d hd)) :
    (∑ a : ↥(O.orbit d hd).labels, σ.value R z (c, a)) =
      (Y.rep d).indicator * R.ratio (Y.rep d).sectionAt *
        ((L.family d hd).value c z * weight (ζ := χ) z) := by
  unfold value testValue
  rw [← Finset.mul_sum]
  apply congrArg ((Y.rep d).indicator * R.ratio (Y.rep d).sectionAt * ·)
  refine ((L.expansion d hd).expand ((B.period hK hu).diagonal (σ.unit c) * z)).symm.trans ?_
  refine ((L.family d hd).weighted_translate (σ.unit c) z).trans ?_
  exact congrArg (fun t => (L.family d hd).value t z * weight (ζ := χ) z) (σ.represents c)

/-- Iterated form. No assertion of absolute convergence for the individual
 unipotent coordinates is needed. -/
theorem Section.row_eq : L.row R d z =
    ∑' c, ∑ a : ↥(O.orbit d hd).labels, σ.value R z (c, a) := by
  simp only [σ.sum_value, tsum_mul_left, tsum_mul_right, row, dite_eq_left hd]

/-- An injection of a finite set of contributing labels covering every
 nonzero entry suffices for regrouping. The entry index itself can be infinite. -/
theorem Section.row_of_embedding {I : Type*} (s : Finset I) (r : I → ℂ)
    (j : ↥s ↪ L.Entry d hd) (hc : Function.support (σ.value R z) ⊆ Set.range j)
    (he : ∀ a : ↥s, r a.val * weight (ζ := χ) z = σ.value R z (j a)) :
    (∑ a ∈ s, r a) * weight (ζ := χ) z = L.row R d z := by
  have hs : Summable (σ.value R z) :=
    summable_of_hasFiniteSupport ((Set.finite_range j).subset hc)
  have hr : L.row R d z = ∑' b, σ.value R z b := by
    rw [σ.row_eq, hs.tsum_prod]
    exact tsum_congr fun c => (tsum_fintype _).symm
  rw [← Finset.sum_attach s r, Finset.sum_mul, hr, ← j.injective.tsum_eq hc, tsum_fintype]
  exact Finset.sum_congr rfl (fun a _ => he a)

end Langlands.Stabilization.Geometric.Descent.StableSum.PlainOrbits.Test
