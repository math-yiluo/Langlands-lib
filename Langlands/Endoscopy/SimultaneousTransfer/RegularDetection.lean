import Langlands.Endoscopy.SimultaneousTransfer.LeviFibers
import Langlands.Endoscopy.SimultaneousTransfer.StableRestriction

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] {G M H K J V : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}

/-- Geometric conjugation inducing a topological group isomorphism of the
rational neutral tori must preserve their chosen measures. -/
def Stable.TorusMeasures (S : Stable E) : Prop := ∀ (p q : Regular φ)
    (e : neutralPoints (S.projection p).i ≃ₜ* neutralPoints (S.projection q).i)
    (x : rationalPoints (geometricGroup H)),
    (∀ a, baseChangeBasePoint (toAlgebraicClosure F) H (e a).val =
      x⁻¹ * baseChangeBasePoint (toAlgebraicClosure F) H a.val * x) →
    MeasurePreserving e (S.measures p).dh (S.measures q).dh

/-- Local constancy for the stable sums on all strongly regular auxiliary points. -/
def StableLocalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : Stable E), S.Coherent → S.TorusMeasures →
    ∀ (k : S.Converges) (f : E.testSpace S.χ),
      IsLocallyConstant (fun p : Regular φ => (S.tests k).orbital p f)

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]

/-- Rows where restriction and the two matching equations apply simultaneously. -/
def AuxiliaryLevi.commonRows (W : AuxiliaryLevi E B) (N : NormData α θ) (n : NormData β σ) :
    Set (Regular ψ) :=
  {p | p ∈ n.rows B ∧ ∃ h : p ∈ W.up.regular, W.up.ambient ⟨p, h⟩ ∈ N.rows E}

/-- Density of the source-regular rows for an individual auxiliary space. -/
def StrongDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffine J.X.left]
    [LocallyOfFiniteType J.X.hom] (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J)
    (N : NormData α θ) (E : Auxiliary θ φ), IsConnectedReductive G →
    FiniteGeometricOuterOrder α → Dense (N.rows E)

/-- Density on the auxiliary Levi with both source-regularity conditions. -/
def CommonDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M H K J V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
    (α : G ≅ G) (β : M ≅ M) (θ : H ≅ H) (φ : J ≅ J) (σ : K ≅ K) (ψ : V ≅ V)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (W : AuxiliaryLevi E B)
    (N : NormData α θ) (n : NormData β σ), IsConnectedReductive G → IsConnectedReductive M →
    FiniteGeometricOuterOrder α → FiniteGeometricOuterOrder β → Dense (W.commonRows N n)

namespace Stable
variable [CharZero F] {S : Stable E} (k : S.Converges)

/-- Detection by any dense set of strongly regular lifts. -/
theorem eq_of_dense (lc : StableLocalStatement.{u}) (coh : S.Coherent) (tor : S.TorusMeasures)
    {s : Set (Regular φ)} (dense : Dense s) {x y : (S.tests k).Q}
    (he : ∀ p ∈ s, (S.tests k).eval p x = (S.tests k).eval p y) : x = y := by
  obtain ⟨f, rfl⟩ := (S.tests k).kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := (S.tests k).kernel.mkQ_surjective y
  have l := lc H J θ φ E S coh tor k
  have eq : (fun p : Regular φ => (S.tests k).orbital p f) =
      (fun p : Regular φ => (S.tests k).orbital p g) :=
    Continuous.ext_on dense (l f).continuous (l g).continuous (fun p hp => he p hp)
  change (S.tests k).classOf f = (S.tests k).classOf g
  exact ((S.tests k).classOf_eq_iff f g).mpr (congrFun eq)

end Stable

variable [CharZero F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Source α} {S : Stable E} {N : NormData α θ}

/-- Verification of stable determination for the actual coefficient family. -/
theorem Factors.determines (A : Factors N D S) (h : D.Converges) (k : S.Converges)
    (R : ∀ δ : N.rows E, N.Representatives E δ.val)
    (lc : StableLocalStatement.{u}) (density : StrongDensityStatement.{u})
    (coh : S.Coherent) (tor : S.TorusMeasures) : (A.matching h k R).Determines := by
  intro f hf
  rw [← Tests.ker_classOf, LinearMap.mem_ker]
  apply Stable.eq_of_dense k lc coh tor (density G H J α θ φ N E D.reductive D.finiteOrder)
  intro p hp
  rw [map_zero]
  exact hf ⟨p, hp⟩

end Langlands.Endoscopy.SimultaneousTransfer
