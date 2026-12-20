import Langlands.Endoscopy.Weighted.RegularChartComparison

/-! # Comparing the positive subgroup indices of two tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

universe u v w r

/-- For tori with the same character lattice action in common tame
coordinates, the maximal compact subgroups have the same index over
their respective positive subgroups. -/
def TorusIndexStatement {k : Type v} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A)
    {L : Type w} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A' : FieldFrame k L} (C : TameFrame A')
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    {U : CommGroupScheme (Spec (CommRingCat.of L))} [IsAffine U.X.left]
    {X : Type r} [AddCommGroup X] [Module.Finite ℤ X]
    (e : X ≃ₗ[ℤ] geometricCharacters T) (d : X ≃ₗ[ℤ] geometricCharacters U)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) : Prop :=
  let R := fun g g' => ∃ τ : TameOperator k, τ.RealizedBy B g ∧ τ.RealizedBy C g'
  (∀ g, ∃ g', R g g') → (∀ g', ∃ g, R g g') →
    (∀ g g', R g g' → latticeAction e g = latticeAction d g') →
    (torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) =
      (torusPositive U hU).relIndex (Plancherel.rationalCommonNormKernel U.toGrp)

end Langlands.Endoscopy.Weighted
