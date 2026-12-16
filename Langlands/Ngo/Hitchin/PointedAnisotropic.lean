import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.PointedEvaluation
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# The anisotropic open from pointed monodromy strata

Ngô §§5.4.7 and 6.1. Vary the mark over a geometric ground field
and descend the resulting open to the original parameter scheme.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Topology (FrontierStratification)

universe u v w

namespace Langlands.Ngo.Hitchin

/-- The pointed anisotropic open for a given open of the regular base. -/
def pointedAnisotropicOpen {B : Scheme.{u}} (X : Over B) [Smooth X.hom]
    {A : Over B} {T C : Over X.left} (rs : C.left.Opens) (a : Parameter X C A)
    (π : T ⟶ C) (x : A ⟶ X) (ani : (regularBase X rs a).left.Opens) :
    (pointedBase X rs a π x).left.Opens :=
  (forgetToRegular X rs a π x) ⁻¹ᵁ ani

/-- The fixed vectors of the second subgroup in the pair are all zero. -/
def VanishingInvariants {G : Type v} [Group G] (V : Type w) [Zero V] [MulAction G V]
    (P : Subgroup G × Subgroup G) : Prop :=
  ∀ v : V, (∀ g ∈ P.2, g • v = v) → v = 0

/-- Restriction to the indicated indices, with the induced order and labels. -/
def RestrictsToIndices {Y : Scheme.{u}} (S : FrontierStratification Y)
    (I : Set S.Index) (U : Y.Opens) : Prop :=
  (∀ y : Y, y ∈ U ↔ S.label y ∈ I) ∧
  ∃ (R : FrontierStratification U.toScheme) (e : R.Index ≃o I),
    ∀ y : U.toScheme, (e (R.label y)).val = S.label (U.ι y)

/-- The forgetful maps for all fixed marks cover the regular base. A locus
on an integral surjective quotient of this base is open if on each pointed
space it is detected geometrically by vanishing invariants of the monotone
monodromy pair. Each pointed inverse image inherits the indicated strata. -/
def PointedAnisotropicStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [Smooth X.hom] (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom]
    (T C : Over X.left) (π : T ⟶ C) [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)] (a : Parameter X C A),
    let Mark := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X
    let P := fun x : Mark => (pointedBase X rs a π (fixedMark X x A)).left
    let p := fun x : Mark => forgetToRegular X rs a π (fixedMark X x A)
    (∀ x : Mark, Etale (p x)) ∧
    (∀ y : (regularBase X rs a).left, ∃ x : Mark, y ∈ Set.range (p x)) ∧
    ∀ (D : Scheme.{u}) (r : (regularBase X rs a).left ⟶ D) [IsIntegralHom r] [Surjective r]
      (L : Set D) (G : Type v) [Group G] (V : Type w) [Zero V] [MulAction G V]
      (S : ∀ x : Mark, FrontierStratification (P x))
      (F : ∀ x : Mark, (S x).Index → Subgroup G × Subgroup G),
      (∀ x : Mark, Monotone (F x)) →
      (∀ (x : Mark) (K : Type u) [Field K] [IsAlgClosed K]
        (z : Spec (CommRingCat.of K) ⟶ P x),
        (z ≫ p x ≫ r) (IsLocalRing.closedPoint K) ∈ L ↔
          VanishingInvariants V (F x ((S x).label (z (IsLocalRing.closedPoint K))))) →
      ∃ U : D.Opens, (U : Set D) = L ∧
        ∀ x : Mark, RestrictsToIndices (S x) {i | VanishingInvariants V (F x i)}
          (pointedAnisotropicOpen X rs a π (fixedMark X x A) (r ⁻¹ᵁ U))

end Langlands.Ngo.Hitchin
