import Langlands.Endoscopy.SimultaneousTransfer.TransitionOrbit

/-! # Stable forms under change of auxiliary datum -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy.SimultaneousTransfer
open scoped PointInstances

universe u

/-- Transport of auxiliary tests and their stable linear forms in the same direction.
Paired orbital evaluations acquire the reciprocal multiplier on the dual. -/
def AuxiliaryDistributionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {H J K V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
    [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
    [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
    {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {S : Stable E} {T : Stable B}
    (L : Transition S T) (I : ChartIso θ σ), L.Aligned I → T.Coherent →
    ∀ (h : S.Converges) (k : T.Converges),
      (∀ f, IsLocallyConstant (fun p : Regular φ => (S.tests h).orbital p f)) →
      (∀ g, IsLocallyConstant (fun q : Regular ψ => (T.tests k).orbital q g)) →
      (∀ f p q, I.map (E.project p) = B.project q →
        (L.testEquiv f).val q = (L.weight p q : ℂ) * f.val p) ∧
      ∃! b : (S.tests h).Q ≃ₗ[ℂ] (T.tests k).Q,
        (∀ f, b ((S.tests h).classOf f) = (T.tests k).classOf (L.testEquiv f)) ∧
        (∀ p q, I.paired E B p q → ∀ x,
          (T.tests k).eval q (b x) = (L.weight p.val q.val : ℂ) * (S.tests h).eval p x) ∧
        ∃! d : Module.Dual ℂ (S.tests h).Q ≃ₗ[ℂ] Module.Dual ℂ (T.tests k).Q,
          (∀ δ x, d δ (b x) = δ x) ∧
          ∀ p q, I.paired E B p q →
            d ((S.tests h).eval p) = (L.weight p.val q.val : ℂ)⁻¹ • (T.tests k).eval q

end Langlands.Stabilization.Conventions
