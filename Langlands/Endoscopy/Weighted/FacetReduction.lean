import Langlands.Endoscopy.Weighted.FacetChart

/-! # The common grade and coordinate reduction on rational Lie lattices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- The full space of graded coordinates before imposing descent. -/
abbrev Residues (R : Set D.I) (k : Type r) [Field k] :=
  ToralPoint D (AlgebraicClosure k) × (R → AlgebraicClosure k)

/-- Simultaneous fixed vectors in the graded coordinates. At a cut outside
the tame value group the corresponding coordinate must vanish. -/
def Transport.grade (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) :
    AddSubgroup (Residues R k) where
  carrier := {z |
    (ringChar k ∣ d.den → z.1 = 0) ∧
    (∀ a : R, ringChar k ∣ (rootDepth v d a).den → z.2 a = 0) ∧
    (∀ (τ : TameOperator k) (χ : D.X), z.1 (t.weight τ χ) = τ.onGrade d (z.1 χ)) ∧
    (∀ (τ : TameOperator k) (a : R), z.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a))}
  zero_mem' := by simp
  add_mem' := by
    rintro z w ⟨hz, hz', ez, ez'⟩ ⟨hw, hw', ew, ew'⟩
    exact ⟨fun h => by simp [hz h, hw h], fun a h => by simp [hz' a h, hw' a h],
      fun τ χ => by simp [ez, ew], fun τ a => by simp [ez', ew', mul_add]⟩
  neg_mem' := by
    rintro z ⟨hz, hz', ez, ez'⟩
    exact ⟨fun h => by simp [hz h], fun a h => by simp [hz' a h],
      fun τ χ => by simp [ez], fun τ a => by simp [ez']⟩

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

local instance lieAdd (C : Chart R P) : AddCommGroup (RationalLie.Space C.G) := inferInstance

/-- Tame coefficients of rational Lie vectors, specified by extension to
the geometric Lie algebra and the given split decomposition. -/
structure Chart.Coordinates (C : Chart R P) where
  coords : RationalLie.Space C.G →+ ToralPoint D B.tameField × (R → B.tameField)
  spec (X : RationalLie.Space C.G) :
    C.expand (B.geometricPoint (coords X).1, fun a => ((coords X).2 a).val) =
      (GeometricLie.extend (SeparableClosure F) C.G X).val

namespace Chart.Coordinates

variable (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ)

/-- The coordinate valuation bounds pulled back to the rational Lie algebra. -/
def lattice : AddSubgroup (RationalLie.Space C.G) where
  carrier := {X | (∀ χ, (f.coords X).1 χ ∈ P.graded.piece d) ∧
    ∀ a : R, (f.coords X).2 a ∈ P.graded.piece (rootDepth v d a)}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    simp only [Set.mem_ofPred_eq, map_add]
    exact ⟨fun χ => (P.graded.piece d).add_mem (hX χ) (hY χ),
      fun a => (P.graded.piece _).add_mem (hX' a) (hY' a)⟩
  neg_mem' := by
    rintro X ⟨hX, hX'⟩
    simp only [Set.mem_ofPred_eq, map_neg]
    exact ⟨fun χ => (P.graded.piece d).neg_mem (hX χ), fun a => (P.graded.piece _).neg_mem (hX' a)⟩

/-- Strict valuation bounds on all toral and root coefficients. -/
def strict : AddSubgroup (RationalLie.Space C.G) where
  carrier := {X | (∀ χ, (d : WithTop ℚ) < P.graded.val ((f.coords X).1 χ)) ∧
    ∀ a : R, (rootDepth v d a : WithTop ℚ) < P.graded.val ((f.coords X).2 a)}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    simp only [Set.mem_ofPred_eq, map_add]
    exact ⟨fun χ => lt_of_lt_of_le (lt_min (hX χ) (hY χ)) (P.graded.val.map_add _ _),
      fun a => lt_of_lt_of_le (lt_min (hX' a) (hY' a)) (P.graded.val.map_add _ _)⟩
  neg_mem' := by
    rintro X ⟨hX, hX'⟩
    simp [hX, hX']

theorem mem_lattice (X : RationalLie.Space C.G) :
    X ∈ f.lattice v d ↔ (∀ χ, (d : WithTop ℚ) ≤ P.graded.val ((f.coords X).1 χ)) ∧
    ∀ a : R, (rootDepth v d a : WithTop ℚ) ≤ P.graded.val ((f.coords X).2 a) := by
  change ((∀ χ, (f.coords X).1 χ ∈ P.graded.piece d) ∧
    ∀ a : R, (f.coords X).2 a ∈ P.graded.piece (rootDepth v d a)) ↔ _
  simp only [P.graded.mem_piece]

theorem mem_strict (X : RationalLie.Space C.G) :
    X ∈ f.strict v d ↔ (∀ χ, (d : WithTop ℚ) < P.graded.val ((f.coords X).1 χ)) ∧
    ∀ a : R, (rootDepth v d a : WithTop ℚ) < P.graded.val ((f.coords X).2 a) := Iff.rfl

/-- Toral coordinates with codomain restricted to the filtration piece. -/
def toralPiece (X : f.lattice v d) : D.X →ₗ[ℤ] P.graded.piece d :=
  (f.coords X.val).1.codRestrict (P.graded.piece d).toIntSubmodule X.property.1

/-- Componentwise reduction before restricting the codomain to fixed points. -/
def leading : f.lattice v d →+ Residues R k where
  toFun X := ((P.graded.reduce d).toIntLinearMap.comp (f.toralPiece v d X),
    fun a => P.graded.reduce (rootDepth v d a) ⟨(f.coords X.val).2 a, X.property.2 a⟩)
  map_zero' := by
    apply Prod.ext
    · ext χ
      change P.graded.reduce d _ = 0
      exact (congrArg (P.graded.reduce d) (show f.toralPiece v d 0 χ = 0 from
        Subtype.ext (by change (f.coords 0).1 χ = 0; simp))).trans (map_zero _)
    · funext a
      exact (congrArg (P.graded.reduce (rootDepth v d a)) (Subtype.ext (by simp))).trans (map_zero _)
  map_add' X Y := by
    apply Prod.ext
    · ext χ
      change P.graded.reduce d (f.toralPiece v d (X + Y) χ) =
        P.graded.reduce d (f.toralPiece v d X χ) + P.graded.reduce d (f.toralPiece v d Y χ)
      rw [← map_add]
      apply congrArg
      apply Subtype.ext
      change (f.coords (X.val + Y.val)).1 χ = (f.coords X.val).1 χ + (f.coords Y.val).1 χ
      simp
    · funext a
      dsimp only [Prod.snd_add, Pi.add_apply]
      rw [← map_add]
      exact congrArg _ (Subtype.ext (by simp))

/-- Reduction is zero precisely at a strict bound in every coordinate. -/
theorem leading_zero_iff (X : f.lattice v d) :
    f.leading v d X = 0 ↔ X.val ∈ f.strict v d := by
  rw [Prod.ext_iff, LinearMap.ext_iff, funext_iff]
  change ((∀ χ, P.graded.reduce d (f.toralPiece v d X χ) = 0) ∧
    ∀ a, P.graded.reduce (rootDepth v d a) ⟨(f.coords X.val).2 a, X.property.2 a⟩ = 0) ↔ _
  simp only [P.graded.ker_reduce]
  rfl

theorem strict_le : f.strict v d ≤ f.lattice v d := by
  rintro X ⟨h, h'⟩
  exact ⟨fun χ => (P.graded.mem_piece _ _).mpr (h χ).le,
    fun a => (P.graded.mem_piece _ _).mpr (h' a).le⟩

/-- Restriction of the range to the common grade. -/
def reduce (t : Transport R k) (h : (f.leading v d).range ≤ t.grade v d) :
    f.lattice v d →+ t.grade v d :=
  (f.leading v d).codRestrict _ fun X => h ⟨X, rfl⟩

theorem reduce_zero_iff (t : Transport R k) (h : (f.leading v d).range ≤ t.grade v d)
    (X : f.lattice v d) : f.reduce v d t h X = 0 ↔ X.val ∈ f.strict v d :=
  Subtype.ext_iff.trans (f.leading_zero_iff v d X)

theorem reduce_surjective (t : Transport R k) (h : (f.leading v d).range = t.grade v d) :
    Function.Surjective (f.reduce v d t h.le) := by
  intro z
  obtain ⟨X, hX⟩ := h.ge z.property
  exact ⟨X, Subtype.ext hX⟩

/-- The first isomorphism theorem, with strict subgroup inside the lattice. -/
def quotient (t : Transport R k) (h : (f.leading v d).range = t.grade v d) :
    (f.lattice v d ⧸ (f.strict v d).comap (f.lattice v d).subtype) ≃+ t.grade v d := by
  have he : (f.strict v d).comap (f.lattice v d).subtype = (f.reduce v d t h.le).ker := by
    ext X
    exact (f.reduce_zero_iff v d t h.le X).symm
  exact (QuotientAddGroup.quotientAddEquivOfEq he).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (f.reduce_surjective v d t h))

end Chart.Coordinates
end Langlands.Endoscopy.Weighted.Facet
