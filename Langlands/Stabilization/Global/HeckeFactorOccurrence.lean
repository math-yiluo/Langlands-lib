import Langlands.Stabilization.Global.HeckeSelectedFactors
import Langlands.Representation.Unitary.DiscretePart

/-! # Local constituents detected by a compact product of operators -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Archimedean Langlands.Analysis

namespace Langlands.Stabilization.Global

universe w i k z d a₁ b₁ c₁ y

/-- A compact product of a local and a complementary operator. -/
def CompactProduct {H : Type} [Group H] {V : Type z} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : H →* (V →L[ℂ] V)) : Prop :=
  ∃ A B : V →L[ℂ] V, (∀ T : V →L[ℂ] V, (∀ g, Commute T (π g)) → Commute A T) ∧
    (∀ g, Commute B (π g)) ∧ IsCompactOperator (A * B) ∧ A * B ≠ 0

/-- The indicated datum includes representatives of all irreducible unitary
representations of the given Hilbert space universe. -/
def LocalFamily.Expansion.Exhausts {X : LocalFamily.{d,a₁}}
    (P : LocalFamily.Expansion.{d,a₁,b₁,c₁} X) (e : X.E) : Prop :=
  ∀ (V : Type z) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : X.H e →* (V →L[ℂ] V)), IsContinuousRepresentation π →
    (∀ g x y, Inner.inner ℂ (π g x) (π g y) = Inner.inner ℂ x y) →
    IsTopologicallyIrreducible π → ∃ (j : P.I) (h : P.coord j = e) (T : (P.rep j).V ≃ₗᵢ[ℂ] V),
      ∀ g x, T ((P.rep j).π g x) = π (cast (congrArg X.H h) g) (T x)

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : HeckeData F G} {X : FamilySystem.{w,i,0} D L a}
  {E : PositiveExpansion.{w,i,0,k,z} X} (K : Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)

/-- Group homomorphism along which the local representation must occur. -/
def atEmbedding (C : ∀ e, K.CompactCoordinates e) (l : K.fixedLabels) (v : K.S) :
    (K.system v).H (K.loc v (K.fixedDatum l)) →* AdelicGroupPoints F (X.group (E.coord l.val)) :=
  (ofPlace F _ v.val).comp (((C (K.fixedDatum l)).point v).symm.toMonoidHom)

/-- A nonzero test operator factoring into local and complementary actions. -/
def Detected (C : ∀ e, K.CompactCoordinates e) (l : K.fixedLabels) (v : K.S) : Prop :=
  let R := E.rep l.val
  let π := R.π.comp (K.atEmbedding C l v)
  ∃ f, R.act f ≠ 0 ∧ ∃ A B : R.V →L[ℂ] R.V,
    (∀ T : R.V →L[ℂ] R.V, (∀ g, Commute T (π g)) → Commute A T) ∧
      (∀ g, Commute B (π g)) ∧ R.act f = A * B

end FamilySystem.PositiveExpansion.Localization

/-- A compact product detects an irreducible closed summand. For unitary
global summands and exhausted local spectra this supplies `SingleFactors`. -/
def HeckeFactorOccurrenceStatement : Prop :=
  (∀ {H : Type} [Group H] {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : H →* (V →L[ℂ] V)),
    (∀ g x y, Inner.inner ℂ (π g x) (π g y) = Inner.inner ℂ x y) → CompactProduct π →
      ∃ M : Submodule ℂ V, IsIrreducibleSubrepresentation
        (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) M) ∧
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : HeckeData F G} {X : FamilySystem.{w,i,0} D L a}
    {E : FamilySystem.PositiveExpansion.{w,i,0,k,z} X}
    (K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)
    (C : ∀ e, K.CompactCoordinates e), K.CoordinateData C →
    (∀ l : K.fixedLabels, (E.rep l.val).PreservesInner) →
    (∀ v e, (K.P v).Exhausts.{z,d,a₁,b₁,c₁} (K.loc v e)) →
    (∀ l v, K.Detected C l v) → K.SingleFactors C

end Langlands.Stabilization.Global
