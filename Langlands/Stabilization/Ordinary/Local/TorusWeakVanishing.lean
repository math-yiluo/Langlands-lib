import Langlands.Stabilization.Ordinary.Local.TorusWeakApproximation
import Langlands.Stabilization.Ordinary.Local.TorusCharacterExtension

/-! # The vanishing argument after Corollary 7.4 -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u z r

/-- A rational zero sum forces vanishing when regular local values can
be transported between the selected full places. -/
def TorusWeakVanishingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (I : Type z) [Fintype I] (v : I → FinitePlace F) (w : ∀ i, FinitePlacesAbove E (v i))
      (a : FinitePlace F) (b : FinitePlacesAbove E a),
      (∀ i, ∀ w' : FinitePlacesAbove E (v i), w' = w i) →
      (∀ b' : FinitePlacesAbove E a, b' = b) →
      Function.Injective (fun i => (w i).val) → (∀ i, (w i).val ≠ b.val) →
      letI : ∀ i, TopologicalSpace (affinePoints T.toGrp (CommAlgCat.of F ((v i).adicCompletion F))) :=
        fun i => affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F ((v i).adicCompletion F))
      ∀ (J : Type r) [Finite J] (χ : J → characterLattice (baseChanged F E T)),
      let X := fun i => affinePoints T.toGrp (CommAlgCat.of F ((v i).adicCompletion F))
      let A := fun i =>
        letI : (w i).1.asIdeal.LiesOver (v i).asIdeal := (w i).2
        {x : X i | ∀ j, characterValuesAt F E ((v i).adicCompletion F)
          ((w i).1.adicCompletion E) T x (χ j) ≠ 1}
      ∀ (e : ∀ i, X i → ℂ), (∀ i, ContinuousOn (e i) (A i)) →
        (∀ i k, ∀ x ∈ A i, ∃ y ∈ A k, e k y = e i x) →
        (∀ y, (∀ j, rationalCharacter F E T (χ j) y ≠ 1) →
          ∑ i, e i (GaloisPoint.extend F ((v i).adicCompletion F) T.toGrp y) = 0) →
        ∀ i, ∀ x ∈ A i, e i x = 0

end Langlands.Stabilization.Ordinary.Local
