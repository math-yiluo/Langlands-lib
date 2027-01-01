import Langlands.Endoscopy.Cover.Levi.Quadratic
import Langlands.Endoscopy.Cover.Levi.QuadraticRoots
import Langlands.Endoscopy.Cover.Levi.InvariantCharacters
import Langlands.Endoscopy.Cover.Levi.Points
import Langlands.Endoscopy.Cover.SL2
import Mathlib.NumberTheory.Padics.ProperSpace

/-! # The split signed cover of a nonsplit quadratic Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Stabilization.Geometric (IsLeviIn)
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.QuadraticLevi
open EllipticSL2 TransferFactor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

local instance affineCommGroup {F : Type} [Field F] (d : F) :
    CommGroup (Lie.AffinePoints (schemeTorus d).toGrp F) := by
  let : IsCommMonObj (schemeTorus d).toGrp.X := (schemeTorus d).comm
  exact CategoryTheory.Hom.commGroup

local instance affineTopology {F : Type} [Field F] [TopologicalSpace F] (d : F) :
    TopologicalSpace (Lie.AffinePoints (schemeTorus d).toGrp F) :=
  torusPointsTopology (T := schemeTorus d)

/-- The element of the norm kernel corresponding to an actual affine point. -/
def coordinate {F : Type} [Field F] (d : F) :
    Lie.AffinePoints (schemeTorus d).toGrp F ≃* Torus d :=
  affineTorusEquiv d (CommAlgCat.of F F)

/-- The root cover for the identity abelianization and its section. The orbit
representative can be either root, so the corresponding lift coordinate can be
the unit or its inverse. The quadratic model always uses the positive root. -/
def PointComparison {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    (d : F) [Fact (¬ IsSquare d)] : Prop :=
  let S := schemeTorus d
  let q := 𝟙 S.toGrp
  let D := datum d
  let A := Lie.AffinePoints S.toGrp F
  let pos := fun r : Root d => D.label r = (2 : ℤ) • primitive d
  IsLeviAbelianization (A := S) q ∧
  IsMaximalTorus (T := S) q ∧
  leviTorusMap (S := S) (A := S) q q = 𝟙 S ∧
  IsHomeomorph (coordinate d) ∧
  (∀ t : A, pointValues F (Extension d) S t (.ofAdd (primitive d)) = (coordinate d t).val) ∧
  (∃ r, pos r) ∧
  (∀ (r : Root d) (t : A), D.value r t =
    (if pos r then (coordinate d t).val else (coordinate d t).val⁻¹) ^ 2) ∧
  D.IsDoubleCover ∧
  ∃ (e : D.LeviCover q ≃ₜ* D.DoubleCover) (l : A →ₜ* D.SignedLift)
    (s : A →ₜ* D.LeviCover q) (hl : LocalClasses d) (c : D.DoubleCover ≃ₜ* rootCover d),
    (∀ x, e x = D.leviToTorus q x) ∧
    (∀ x, (e.symm x).val = (x, D.projection x)) ∧
    (∀ a, e (D.leviInl q a) = D.inl a) ∧
    (∀ t, (l t).1 = 1 ∧ (l t).2.val.1 = t ∧ ∀ O : D.Orbit,
      (l t).2.val.2 O = if pos O.out then (coordinate d t).val else (coordinate d t).val⁻¹) ∧
    (∀ t, e (s t) = D.toCover (l t)) ∧
    (∀ t, D.leviProjection q (s t) = t) ∧
    (∀ x, rootProjection d (c x) = coordinate d (D.projection x)) ∧
    (∀ a, c (D.inl a) = EndoscopicSL2.coverInclusion hl a) ∧
    ∀ t, c (e (s t)) = rootSection d (coordinate d t)

/-- The geometric and topological properties realized by the explicit fields. -/
def LocalExample {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    (d : F) [Fact (¬ IsSquare d)] : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap F (Extension d))
  IsTwistedLevi (schemeEmbed d) ∧ IsSplitTorus (B.obj (schemeTorus d).toGrp) ∧
  IsLeviIn (B.map (schemeEmbed d)) ∧ ¬ IsSplitTorus (schemeTorus d).toGrp ∧
  ¬ IsLeviIn (schemeEmbed d) ∧ PointComparison d

/-- The comparison over local fields of characteristic zero, including the
real circle and the norm kernel of ℚₚ(√p) for every prime p. -/
def LocalCoversStatement : Prop :=
  (∀ (F : Type) [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    (d : F) [Fact (¬ IsSquare d)], LocalExample d) ∧
  (∃ _ : Fact (¬ IsSquare (-1 : ℝ)), LocalExample (-1 : ℝ) ∧
    Nonempty (Torus (-1 : ℝ) ≃ₜ* Circle)) ∧
  ∀ (p : ℕ) [Fact p.Prime], ∃ _ : Fact (¬ IsSquare (p : ℚ_[p])), LocalExample (p : ℚ_[p])

end Langlands.Endoscopy.Cover.QuadraticLevi
