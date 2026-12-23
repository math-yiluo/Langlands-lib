import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Consistency and relative factors for the ordinary kernel comparison -/

namespace Langlands.Endoscopy.LieGlobal

open _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open LieKernel LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj Weighted.RationalLie LieKernel.Instances

universe u

/-- The prescribed-place ordinary output, also for non-quasi-split inner forms.
Existence of the orbit presentations is part of the conclusion. -/
def OrdinaryKernels : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ),
    OrdinaryGeometry C D → C.Compatible P R Q → OrdinaryComparison K D P Q

/-- The same two sums as `OrdinaryAt` with the factors expressed relative
to the pair `(y₀, x₀)`. The denominator is independent of both summation indices. -/
def OrdinaryRatioAt {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {D : OrdinaryData G H} {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    (y₀ : Space H) (x₀ : Space G) {y : Space H} {z : Space G} (R : OrdinaryReps K D y z) : Prop :=
  P.gamma * (∑ i, (D.Δ y (R.X.point i) / D.Δ y₀ x₀) * P.iHat (R.X.point i) z) =
  Q.gamma * (∑ j, ∑ k, ((R.classes k).n : ℂ)⁻¹ * (D.Δ (R.Z.point k) z / D.Δ y₀ x₀) *
    Q.iHat (R.Y.point j) (R.Z.point k))

/-- Given finite rational transversals, absence of an image pair suffices
for comparison. In general the comparison is equivalent to the relative
identities at every possible image pair used as reference. -/
def OrdinaryReductionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    OrdinaryFinite K D →
      ((¬ ∃ y x, D.image y x) → OrdinaryComparison K D P Q) ∧
      (OrdinaryComparison K D P Q ↔
        ∀ y₀ x₀, D.image y₀ x₀ → ∀ y ∈ D.rows, ∀ z, Regular G z →
          ∀ R : OrdinaryReps K D y z, OrdinaryRatioAt P Q y₀ x₀ R)

end Langlands.Endoscopy.LieGlobal
