import Langlands.Stabilization.Ordinary.Local.TorusWeakVanishing

/-! # Proportionality on a regular torus locus at a finite place -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u z r

/-- From a kernel inclusion at regular rational points to a locally constant
coefficient, or vanishing on a subspace where the first family vanishes. -/
def TorusLocalProportionalityStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (v : FinitePlace F) (w : FinitePlacesAbove E v)
      (a : FinitePlace F) (b : FinitePlacesAbove E a),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
      (∀ b' : FinitePlacesAbove E a, b' = b) → w.val ≠ b.val →
      letI := affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F (v.adicCompletion F))
      ∀ (J : Type r) [Finite J] (χ : J → characterLattice (baseChanged F E T)),
      let X := affinePoints T.toGrp (CommAlgCat.of F (v.adicCompletion F))
      let A :=
        letI : w.1.asIdeal.LiesOver v.asIdeal := w.2
        {x : X | ∀ j, characterValuesAt F E (v.adicCompletion F)
          (w.1.adicCompletion E) T x (χ j) ≠ 1}
      let d := fun y : affinePoints T.toGrp (CommAlgCat.of F F) =>
        GaloisPoint.extend F (v.adicCompletion F) T.toGrp y
      ∀ (M : Type z) [AddCommGroup M] [Module ℂ M] (L B : X → M →ₗ[ℂ] ℂ),
        (∀ f, IsLocallyConstant (fun x : A => L x.val f)) →
        (∀ f, IsLocallyConstant (fun x : A => B x.val f)) →
        (∀ y, (∀ j, rationalCharacter F E T (χ j) y ≠ 1) →
          ∀ f, L (d y) f = 0 → B (d y) f = 0) →
        ((∀ x : A, ∃ g, L x.val g ≠ 0) →
          ∃ e : A → ℂ, IsLocallyConstant e ∧ ∀ x : A, ∀ f, B x.val f = e x * L x.val f) ∧
        ((∀ x : A, ∀ f, L x.val f = 0) → ∀ x : A, ∀ f, B x.val f = 0)

end Langlands.Stabilization.Ordinary.Local
