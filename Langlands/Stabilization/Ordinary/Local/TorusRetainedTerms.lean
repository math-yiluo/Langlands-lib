import Langlands.Stabilization.Ordinary.Local.TorusCharacterExtension
import Langlands.Global.AdelicFunctoriality.Extension

/-! # The remaining local terms in the three-place argument -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global Langlands.Tate
open Langlands.GroupScheme.TorusPointsTensorGalois Langlands.ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory NumberField NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u z

namespace TorusNorm

/-- On regular rational points, the summand is obtained from a function of
the local point continuous where the specified characters avoid one. -/
def IsLocalTerm (F E K L : Type u) [Field F] [Field E] [Field K] [Field L]
    [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L] [Algebra K L]
    [IsScalarTower F E L] [IsScalarTower F K L] [TopologicalSpace K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) {I : Type z}
    (χ : I → characterLattice (baseChanged F E T))
    (e : affinePoints T.toGrp (CommAlgCat.of F F) → ℂ) : Prop :=
  letI := affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F K)
  ∃ f : affinePoints T.toGrp (CommAlgCat.of F K) → ℂ,
    ContinuousOn f {x | ∀ i, characterValuesAt F E K L T x (χ i) ≠ 1} ∧
    ∀ y, (∀ i, rationalCharacter F E T (χ i) y ≠ 1) →
      e y = f (GaloisPoint.extend F K T.toGrp y)

/-- A term at a place below a designated finite place or an infinite place. -/
def IsRetainedTerm (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (W : Finset (FinitePlace E)) {I : Type z} (χ : I → characterLattice (baseChanged F E T))
    (e : affinePoints T.toGrp (CommAlgCat.of F F) → ℂ) : Prop :=
  (∃ (v : FinitePlace F) (w : W) (_ : w.val.asIdeal.LiesOver v.asIdeal),
    IsLocalTerm F E (v.adicCompletion F) (w.val.adicCompletion E) T χ e) ∨
  (∃ (v : NumberField.InfinitePlace F) (w : NumberField.InfinitePlace E) (_ : w.LiesOver v),
    letI : IsScalarTower F E w.Completion := .of_algebraMap_eq fun x => by
      apply NumberField.InfinitePlace.Completion.ext
      simp [NumberField.InfinitePlace.Completion.algebraMap_toCompletion,
        UniformSpace.Completion.algebraMap_def, WithAbs.algebraMap_right_apply]
    IsLocalTerm F E v.Completion w.Completion T χ e)

end TorusNorm

open TorusNorm

/-- A retained term has a continuous representative on the regular locus of
the retained character tuples, agreeing on every regular principal tensor. -/
def TorusRetainedTermsStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left],
    IsSplitTorus (baseChanged F E T).toGrp →
    ∀ (W : Finset (FinitePlace E)) (I : Type z) (χ : I → characterLattice (baseChanged F E T))
      (e : affinePoints T.toGrp (CommAlgCat.of F F) → ℂ), IsRetainedTerm F E T W χ e →
      let D := latticeRepresentation F E T
      let φ := fun i => latticeForm (baseChanged F E T) (χ i)
      ∃ k : CharacterValues D W → ℂ, ContinuousOn k (regularComponents (D := D) W φ) ∧
        ∀ (y : affinePoints T.toGrp (CommAlgCat.of F F))
          (a : (unitsRepresentation F E ⊗ D).ρ.invariants),
          GaloisPoint.extend F E T.toGrp y = (coefficientEvaluation F E T a.val).toMul →
          (∀ i, rationalCharacter F E T (χ i) y ≠ 1) →
          k (coordinates D W (principal D a)) = e y

end Langlands.Stabilization.Ordinary.Local
