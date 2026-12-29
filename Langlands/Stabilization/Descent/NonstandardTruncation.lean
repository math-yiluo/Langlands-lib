import Langlands.Stabilization.Descent.NonstandardParabolic
import Langlands.TraceFormula.GeometricKernel.Evaluation

/-! # Dilation in the unipotent term of the truncated geometric kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.Nonstandard

open Global GroupScheme Endoscopy.Weighted TraceFormula TraceFormula.TwistedParabolic
open TraceFormula.GeometricKernel
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

namespace Parabolic

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A : Pinned F} {P : Pins V}

local instance affineLeft (A : Pinned F) : IsAffine A.group.X.left :=
  isAffine_of_isAffineHom A.group.X.hom

private local instance : MeasurableSpace (Adeles F) := borel _

abbrev Truncation (A : Pinned F) := TraceFormula.Ordinary.Truncation.Data F A.group
abbrev AdelicTest (A : Pinned F) := ↥(GeometricKernel.tests F A.group)

/-- The rational coarse class of the identity in the ordinary group. -/
def unip (A : Pinned F) := coarseClass (Iso.refl A.group) 1

def row (D : Truncation A) (J : Index D.identityAction.perm)
    (f : AdelicTest A) (x : AdelicGroupPoints F A.group) : ℂ :=
  Adelic.kernel D.i D.ν D.reductive (roots D.identityAction.perm J)
    (Iso.refl A.group) 1 f.val (unip A) x x

/-- At each parabolic and adelic point the two kernels have Lie expressions
in common coordinates, with the same normalization of the radical measure. -/
def Unfolds (D : Truncation A) (P : Pins V) (f g : AdelicTest A)
    (φ ψ : LieFamily P → ℂ) : Prop :=
  ∀ (J : Index D.identityAction.perm) (x : AdelicGroupPoints F A.group),
    ∃ (M : Submodule F A.lie) (n : ℕ) (C : Coordinates P M n)
      (ν : Measure (Radical F n)), ν.IsAddHaarMeasure ∧
      row D J f x = C.kernel ν φ ∧ row D J g x = C.kernel ν ψ

end Parabolic

open Langlands.Stabilization.Descent.Nonstandard.Parabolic

/-- The equality of VI.5.7 (5) before and after polynomial continuation. -/
def NonstandardTruncationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ), q ≠ 0 →
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    ∀ (A : Pinned F) (P : Pins V) (D : Parabolic.Truncation A)
      (f g : AdelicTest A) (φ : LieFamily P → ℂ),
    Unfolds D P f g φ (pull q φ) →
    (∀ J x, row D J g x = row D J f x) ∧
    D.integrated D.identityAction 1 (unip A) g.val =
      D.integrated D.identityAction 1 (unip A) f.val ∧
    ∃ o : Classes (Iso.refl A.group), unip A = o.val ∧
      ∀ (d : ℕ) (h : D.HasExpansion D.identityAction 1 d) t,
        h.evaluation (s := o.val) (.inr ⟨o, rfl⟩) t g =
        h.evaluation (s := o.val) (.inr ⟨o, rfl⟩) t f

end Langlands.Stabilization.Descent.Nonstandard
