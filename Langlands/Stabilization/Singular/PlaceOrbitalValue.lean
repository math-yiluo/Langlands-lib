import Langlands.Stabilization.Singular.IntegralClassSupport

/-! # Orbital coefficients on the classes of a completion -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula Langlands.BaseChange
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Singular
open Elliptic

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The local points matching the transported class. -/
def placeLocus (r : SemisimpleDatum F G) (v : Place F) : Set (PlaceGroupPoints F G v) :=
  {y | MatchesAt r v (ConjClasses.mk y)}

/-- Local orbital integral on the matching classes, extended by zero. -/
def placeOrbitalValue [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (r : SemisimpleDatum F G) (v : Place F) {dg : Measure (PlaceGroupPoints F G v)}
    (m : RegularOrbitalMeasures (MonoidHom.id _) dg (placeLocus r v))
    (f : PlaceGroupPoints F G v → ℂ) (c : ConjClasses (PlaceGroupPoints F G v)) : ℂ :=
  if h : MatchesAt r v c then orbitalValue m f ⟨Classical.choose c.exists_rep, by
    change MatchesAt r v _
    rw [Classical.choose_spec c.exists_rep]
    exact h⟩ else 0

/-- Compact local finiteness, descent of the orbital integral and normalized
unit values on the completions in a nonempty adelic geometric class. -/
def PlaceOrbitalValueStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G)
    (x : AdelicGroupPoints F G) (hx : r.InClass x) (v : Place F),
    let a : AdelicClasses F G r.geometricClass := ⟨ConjClasses.mk x, hx⟩
    (∀ C : Set (PlaceGroupPoints F G v), IsCompact C →
      {c | MatchesAt r v c ∧ ∃ z ∈ C, ConjClasses.mk z = c}.Finite) ∧
    ∀ (dg : Measure (PlaceGroupPoints F G v)) [dg.IsHaarMeasure]
      (m : RegularOrbitalMeasures (MonoidHom.id _) dg (placeLocus r v)),
      CentralizerMeasuresConjugate m →
      (∀ f : PlaceGroupPoints F G v → ℂ,
        (∀ z : placeLocus r v, placeOrbitalValue r v m f (ConjClasses.mk z.val) = orbitalValue m f z) ∧
        (∀ c, placeOrbitalValue r v m f c ≠ 0 → MatchesAt r v c) ∧
        (HasCompactSupport f → (Function.support (placeOrbitalValue r v m f)).Finite)) ∧
      ∀ (S : Finset (Place F)) (U : ∀ w, Subgroup (PlaceGroupPoints F G w)),
        IntegralClassCondition r x S U → v ∉ S → IsOpen (U v : Set (PlaceGroupPoints F G v)) →
        IsCompact (U v : Set (PlaceGroupPoints F G v)) →
        dg (U v : Set (PlaceGroupPoints F G v)) = 1 → ∀ h : atPlace F G v x ∈ placeLocus r v,
        m.centralizer ⟨atPlace F G v x, h⟩ (Subtype.val ⁻¹' (U v : Set (PlaceGroupPoints F G v))) = 1 →
        ∀ c, placeOrbitalValue r v m ((U v : Set (PlaceGroupPoints F G v)).indicator (fun _ => 1)) c =
          if c = classAt a v then 1 else 0

end Langlands.Stabilization.Singular
