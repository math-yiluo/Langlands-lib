import Langlands.Stabilization.Elliptic.SL2.AdelicTrace
import Langlands.GroupScheme.SpecialLinear
import Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction
import Langlands.ClassFieldTheory.Global.Artin.IdeleComparison
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

/-! # Rational and adelic determinant classes in the same geometric fibre -/

noncomputable section

open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.Endoscopy.EllipticSL2 Langlands.Global Langlands.GroupScheme
open Langlands.ClassFieldTheory.Global

namespace Langlands.Stabilization.Elliptic.SL2

set_option autoImplicit false

universe u

variable (F : Type u) [Field F] [NumberField F]

/-- The split group with the two specified matrix indices. -/
abbrev group := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)

/-- Matrix coordinates on affine points. -/
abbrev coordinates (A : Type u) [CommRing A] [Algebra F A] :=
  SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) (CommAlgCat.of F A)

variable {F} {d : F}

/-- Geometric class of the norm-one matrix. -/
def geometric (z : Torus d) : GeometricClass F (group F) :=
  ConjClasses.mk ((coordinates F (AlgebraicClosure F)).symm
    (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) (embed d z)))

/-- Quadratic norm classes of field units. -/
abbrev FieldLabels (d : F) := Fˣ ⧸ (Units.map (Algebra.norm F (S := Extension d))).range

/-- The full idelic norm quotient, including the archimedean factors. -/
abbrev IdeleLabels (d : F) [Fact (¬ IsSquare d)] :=
  letI := NumberField.of_module_finite F (Extension d)
  QuadraticIdeleNormClass F (Extension d)

/-- The sign on the idelic quotient induced by the global arithmetic Artin symbol. -/
def sign (d : F) [Fact (¬ IsSquare d)] : IdeleLabels d →* ℂ :=
  letI := NumberField.of_module_finite F (Extension d)
  quadraticIdeleNormClassSign F (Extension d)

/-- Label of a determinant in the units of the full adele ring. -/
def ideleLabel (d : F) [Fact (¬ IsSquare d)] (t : (Adeles F)ˣ) : IdeleLabels d :=
  letI := NumberField.of_module_finite F (Extension d)
  QuotientGroup.mk (Artin.nyllIdeleEquiv.symm t)

/-- Label of a principal idèle given its rational norm class. -/
def toIdeles (d : F) [Fact (¬ IsSquare d)] (t : FieldLabels d) : IdeleLabels d :=
  letI := NumberField.of_module_finite F (Extension d)
  (principalQuadraticNormClassEquiv F (Extension d) t).val

/-- Labelling rules on representatives in the two fibres. -/
structure Labels {d : F} [Fact (¬ IsSquare d)] (z : Torus d) where
  rational : RationalClasses F (group F) (geometric z) ≃ FieldLabels d
  adelic : AdelicClasses F (group F) (geometric z) ≃ IdeleLabels d
  rational_spec : ∀ (c : RationalClasses F (group F) (geometric z))
    (x : SectionPoints F (group F)), ConjClasses.mk x = c.val →
    let y := coordinates F F (extendSection F (group F) F x)
    (∃ g, Transports (embed d z) y g) ∧
    ∀ g, Transports (embed d z) y g →
      rational c = QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)
  adelic_spec : ∀ (c : AdelicClasses F (group F) (geometric z))
    (x : AdelicGroupPoints F (group F)), ConjClasses.mk x = c.val →
    let base := Matrix.SpecialLinearGroup.map (diagonal F) (embed d z)
    let y := coordinates F (Adeles F) x
    (∃ g, Transports base y g) ∧
    ∀ g, Transports base y g → adelic c = ideleLabel d (Matrix.GeneralLinearGroup.det g)

/-- The norm comparison, canonical classification, compatibility with localization and
criterion for a unique rational lift in Labesse–Langlands (5.7)–(5.8). -/
def DeterminantStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)],
    (∀ t : (Adeles F)ˣ, ideleLabel d t = 1 ↔
      t ∈ (Units.map (Algebra.norm (Adeles F) (S := Extension (diagonal F d)))).range) ∧
    (∀ k : Fˣ, ideleLabel d (diagonalUnits F k) = toIdeles d (QuotientGroup.mk k)) ∧
    (∀ t : (Adeles F)ˣ, ideleLabel d t⁻¹ = ideleLabel d t) ∧
    ∀ z : Torus d, z.val.val.im ≠ 0 →
      let loc := localize F (group F) (geometric z)
      Nonempty (Labels z) ∧ Subsingleton (Labels z) ∧ Function.Injective loc ∧
      ∀ L : Labels z,
        (∀ c, L.adelic (loc c) = toIdeles d (L.rational c)) ∧
        (∀ a, sign d (L.adelic a) = 1 ↔ ∃! c, loc c = a) ∧
        (∃ a, sign d (L.adelic a) = -1) ∧
        ∀ a, (1 + sign d (L.adelic a)) / 2 = (Set.range loc).indicator (fun _ => (1 : ℂ)) a

end Langlands.Stabilization.Elliptic.SL2
