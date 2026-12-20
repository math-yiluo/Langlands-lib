import Langlands.Endoscopy.SimultaneousTransfer.Stable
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- The projected neutral centralizer is a torus, even if the full centralizer
of the projected element is larger than the image of the full centralizer. -/
def AuxiliaryTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (p : Regular φ) (Q : E.Projection p),
      IsTorus (identityComponent Q.Z)

variable {F : Type u} [Field F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}

/-- Compatible Levi inclusions on a central extension and its quotient. -/
structure AuxiliaryLevi (E : Auxiliary θ φ) (B : Auxiliary σ ψ) where
  down : LeviCoordinates θ σ
  up : LeviCoordinates φ ψ
  center : B.C ≅ E.C
  inclusion : (up.levi ≫ up.incl) ≫ E.π = B.π ≫ down.levi ≫ down.incl
  central : B.i ≫ up.levi ≫ up.incl = CommGroupScheme.groupHom center.hom ≫ E.i
  project : ∀ y, E.project (up.chart.j y) = down.chart.j (B.project y)
  radical : down.chart.U ≃ₜ* up.chart.U
  sectionU : ∀ u, E.project (radical u).val = u.val

variable {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (L : AuxiliaryLevi E B)
  (S : Stable E) (T : Stable B)

namespace AuxiliaryLevi

/-- The integral uses the downstairs Haar measures and the upstairs test. -/
def constant (f : E.testSpace S.χ) (y : rationalPoints N) : ℂ :=
  (L.down.chart.root (B.project y) : ℂ) *
    ∫ z : L.down.chart.U × L.down.chart.K,
      f.val (S.action.act z.2.val ((rationalTwist φ).right (L.up.chart.j y) (L.radical z.1).val))
        ∂L.down.chart.du.prod L.down.chart.dk

/-- The auxiliary character restricts through the identified central torus. -/
def SameCharacter : Prop :=
  T.χ = S.χ.comp (rationalPoints.map (CommGroupScheme.groupHom L.center.hom))

/-- The ambient and Levi measures on the quotient groups use a common
neutral centralizer for every upstairs point regular on both sides. -/
structure Measures : Prop where
  iwasawa : L.down.chart.Iwasawa S.dg T.dg
  common : ∀ p : L.up.regular,
    ∃ e : neutralPoints (T.projection p.val).i ≃ₜ*
      neutralPoints (S.projection (L.up.ambient p)).i,
      (∀ a, (e a).val = L.down.chart.i a.val) ∧
      MeasurePreserving e (T.measures p.val).dh (S.measures (L.up.ambient p)).dh

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType N.X.hom] in
include S T in
/-- The two projected models verify the domain of the determinant statements. -/
theorem toral [CharZero F] (t : AuxiliaryTorusStatement.{u}) (p : L.up.regular) :
    L.down.Toral (B.project p.val.val) := by
  refine ⟨⟨(T.projection p.val).toSemisimpleModel, ?_⟩, ?_⟩
  · exact t M N σ ψ B p.val (T.projection p.val)
  · let toralAt (x : rationalPoints H) := ∃ g : SemisimpleModel θ x, IsTorus (identityComponent g.Z)
    change toralAt (L.down.chart.j (B.project p.val.val))
    rw [← L.project]
    exact ⟨(S.projection (L.up.ambient p)).toSemisimpleModel,
      t H J θ φ E (L.up.ambient p) (S.projection (L.up.ambient p))⟩

end AuxiliaryLevi

/-- The lifted constant term preserves the prescribed central character and
compact support modulo the center. -/
def AuxiliaryTestStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J M N : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (σ : M ≅ M) (ψ : N ≅ N)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (L : AuxiliaryLevi E B)
    (S : Stable E) (T : Stable B), L.SameCharacter S T →
    ∃! C : E.testSpace S.χ →ₗ[ℂ] B.testSpace T.χ, ∀ f y, (C f).val y = L.constant S f y

/-- Individual auxiliary orbital integrals compare before summing stably. -/
def AuxiliaryOrbitStatement : Prop :=
  AuxiliaryTorusStatement.{u} → LeviJacobianStatement.{u} → LeviDiscriminantStatement.{u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J M N : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom M.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (σ : M ≅ M) (ψ : N ≅ N)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (L : AuxiliaryLevi E B)
    (S : Stable E) (T : Stable B), L.SameCharacter S T → L.Measures S T →
    ∀ (h : S.Converges) (k : T.Converges) (p : L.up.regular)
      (f : E.testSpace S.χ) (g : B.testSpace T.χ), (∀ y, g.val y = L.constant S f y) →
      T.normalized k p.val g = S.normalized h (L.up.ambient p) f

end Langlands.Endoscopy.SimultaneousTransfer
