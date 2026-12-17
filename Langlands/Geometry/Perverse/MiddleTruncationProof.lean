import Langlands.Geometry.Perverse.DualizingVanishingProof
import Langlands.Geometry.Perverse.LisseVerdierDualProof
import Langlands.Geometry.Perverse.SmoothReductionProof

/-! # Middle truncation over finite fields and their algebraic closures -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

set_option maxHeartbeats 1600000 in
/-- A lisse sheaf in degree zero on a smooth irreducible affine of dimension
`d` is right orthogonal to the middle upper bound `d - 1`. -/
theorem smoothOrthogonality : SmoothOrthogonalityStatement.{u} := by
  intro F _ hF ℓ _ hne X _ _ a _ _ d _ M hM A hA f
  have : PerfectField F := by
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · infer_instance
    · have : IsAlgClosed F := halg.1
      infer_instance
  have : Fact (ringChar F).Prime := by
    constructor
    rcases hF with hf | ⟨k, hk, hfin, ha, halg⟩
    · exact CharP.prime_ringChar F
    · rw [← Algebra.ringChar_eq k F]
      exact CharP.prime_ringChar k
  have : Fact (ringChar F ≠ ℓ) := ⟨hne⟩
  let Y := Over.mk a
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType a)
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact a)
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated a)
  have : SmoothOfRelativeDimension d Y.hom := inferInstanceAs (SmoothOfRelativeDimension d a)
  let B := lisseSingle ℓ M hM
  let D := verdierDual ℓ (X := Y) B
  obtain ⟨⟨N, ⟨e⟩⟩, he⟩ := lisseVerdierDual F ℓ Y d M hM
  have hD : D.obj.IsLE (-(2 * d : ℤ)) := DerivedCategory.TStructure.t.isLE_of_iso e.symm _
  have hv := dualizingVanishing F ℓ Y d
    (topologicalKrullDim_le_of_smoothOfRelativeDimension a d)
    (-(2 * d : ℤ)) ((d : ℤ) - 1) (by omega) D A hD hA
  obtain ⟨E⟩ := he A
  have h : (ObjectProperty.homMk f : A ⟶ B) = 0 :=
    E.injective ((hv (E _)).trans (hv (E 0)).symm)
  exact congrArg (fun g : A ⟶ B ↦ g.hom) h

/-- Middle truncation triangles exist at every cut. -/
theorem middleTruncation : MiddleTruncationStatement.{u} :=
  smoothReduction smoothOrthogonality

/-- The scheme-level form used by the construction of the t-structure. -/
theorem hasMiddleCut (F : Type u) [Field F] (hF : IsFiniteOrGeometric F)
    (ℓ : ℕ) [Fact ℓ.Prime] (hne : ringChar F ≠ ℓ)
    (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (n : ℤ) : HasMiddleCut ℓ X n :=
  fun K ↦ middleTruncation F hF ℓ hne X a K n

end Langlands.Geometry.Perverse
