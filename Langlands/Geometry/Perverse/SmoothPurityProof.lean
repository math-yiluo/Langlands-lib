import Langlands.Geometry.Perverse.SmoothPurity
import Langlands.Geometry.Perverse.ArithmeticWeightsProof
import WeilConjectures.WeilSheaf.VerdierDualLocalization
import WeilConjectures.WeilSheaf.SmoothPurityDescentUnit
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafWeightOperations
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed

/-! # From punctual purity to purity of smooth coefficients -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

lemma weilPure_of_lisse {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ} {P : WeilSheaf k ℓ X} (hP : P.IsLisse)
    (hp : P.IsPunctuallyPureOfWeight ι w) : WeilPure ι w (WeilSheaf.toComplex.obj P) := by
  refine ⟨(WeilComplex.isMixedOfWeightsAtMost_toComplex_iff P).2 hp.isMixedOfWeightsAtMost, ?_⟩
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  obtain ⟨e⟩ := WeilComplex.nonempty_verdierDual_toComplex_iso_of_isLisse d P hP
  have ht := (WeilSheaf.isPunctuallyPureOfWeight_adicConstant (k₀ := k) (l := ℓ) (X := X)
    (ι := ι)).tateTwist (d : ℤ)
  have hm := WeilSheaf.IsPunctuallyPureOfWeight.tensorObj hP.dual (hp.dual hP) ht
  have hs := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).2
    hm.isMixedOfWeightsAtMost).shift (2 * d : ℤ)
  rw [show -w + (0 - 2 * ((d : ℤ) : ℝ)) + ((2 * d : ℤ) : ℝ) = -w by push_cast; ring] at hs
  exact hs.of_iso e.symm

theorem smoothPurity : SmoothPurityStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ d _
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : SmoothOfRelativeDimension d (X.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension d X.hom›
  have h : ArithmeticPure ι 0 X (𝟙_ (Db ℓ X.left)) := by
    have hp := weilPure_of_lisse d (WeilSheaf.isLisse_adicConstant k ℓ X.left)
      (WeilSheaf.isPunctuallyPureOfWeight_adicConstant (ι := ι))
    exact hp.of_iso (WeilComplex.finiteBaseNativeDescentUnitIso (k₀ := k) (l := ℓ)
      (X := X.left)).symm
  refine ⟨fun _ _ ↦ weilPure_of_lisse d, h, ?_⟩
  intro Y _ _ _ f _
  obtain ⟨p, _, hp⟩ := (arithmeticWeights k ℓ X).2 Y f
  exact ⟨p, hp ι 0 _ h⟩

end Langlands.Geometry.Perverse
