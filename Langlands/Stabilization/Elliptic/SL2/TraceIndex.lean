import Langlands.Stabilization.Elliptic.SL2.Determinant

/-! # Indexing stable elliptic traces by inverse pairs of torus points -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Endoscopy.EllipticSL2
open scoped MatrixGroups CategoryTheory.MonObj

set_option autoImplicit false

/-- One quadratic subfield of the algebraic closure per isomorphism class. -/
abbrev Quadratics (F : Type) [Field F] :=
  {E : IntermediateField F (AlgebraicClosure F) // Module.finrank F E = 2}

/-- A choice of square root coordinate in the given subfield. -/
structure Presentation {F : Type} [Field F] (E : Quadratics F) where
  d : F
  nonsquare : ¬ IsSquare d
  equiv : Extension d ≃ₐ[F] E.val

/-- All regular elements of the rational norm-one torus in this coordinate. -/
abbrev RegularPoints {F : Type} [Field F] (d : F) :=
  {z : Torus d // z.val.val.im ≠ 0}

/-- Traces of determinant-one matrices with irreducible characteristic polynomial. -/
abbrev EllipticTrace (F : Type) [Field F] := {t : F // ¬ IsSquare (t ^ 2 - 4)}

variable {F : Type} [Field F] [NumberField F]

/-- The disjoint union in the regular torus sum. -/
abbrev TorusPoints (p : ∀ E : Quadratics F, Presentation E) :=
  Σ E : Quadratics F, RegularPoints (p E).d

/-- The trace map and its geometric classes, with both elements of every
fibre specified inside a single quadratic field. -/
structure TraceIndex (p : ∀ E : Quadratics F, Presentation E) where
  tr : TorusPoints p → EllipticTrace F
  cl : EllipticTrace F ↪ GeometricClass F (group F)
  tr_spec : ∀ E z, (tr ⟨E, z⟩).val = (embed (p E).d z.val).val.trace
  cl_spec : ∀ E z, cl (tr ⟨E, z⟩) = geometric z.val
  rational : ∀ (t : EllipticTrace F) (δ : SL(2, F)),
    ConjClasses.mk ((coordinates F (AlgebraicClosure F)).symm
      (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) δ)) = cl t ↔
        δ.val.trace = t.val
  fibre : ∀ E z, ∃ w : RegularPoints (p E).d, w.val = z.val⁻¹ ∧ w ≠ z ∧
    ∀ v : TorusPoints p, tr v = tr ⟨E, z⟩ ↔ v = ⟨E, z⟩ ∨ v = ⟨E, w⟩
  card : ∀ t : EllipticTrace F, Nat.card {v : TorusPoints p // tr v = t} = 2

/-- Every quadratic extension has exactly one representative. For arbitrary
square root coordinates the stable trace index exists and is unique. -/
def TraceIndexStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (L : Type) [Field L] [Algebra F L] [Algebra.IsQuadraticExtension F L],
      ∃! E : Quadratics F, Nonempty (L ≃ₐ[F] E.val)) ∧
    Nonempty (∀ E : Quadratics F, Presentation E) ∧
    ∀ p : ∀ E : Quadratics F, Presentation E,
      Nonempty (TraceIndex p) ∧ Subsingleton (TraceIndex p)

end Langlands.Stabilization.Elliptic.SL2
