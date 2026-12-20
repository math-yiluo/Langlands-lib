import Langlands.Endoscopy.SimultaneousTransfer.Stable

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

/-- A stable class upstairs contains a rational point whose projection,
up to rational twisted conjugacy downstairs, is in `K`. -/
def Auxiliary.meets (K : Set (rationalPoints H)) (p : Regular φ) : Prop :=
  ∃ q : Regular φ, geometricConjugate φ p.val q.val ∧
    ∃ x : rationalPoints H, (rationalTwist θ).conj x (E.project q.val) ∈ K

namespace Stable
variable {E} [TopologicalSpace F] [IsAffine H.X.left] [IsAffine J.X.left]
  [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] {S : Stable E} (s : S.Converges)

omit [LocallyOfFiniteType J.X.hom] in
theorem support (y : (S.tests s).Q) : ∃ K : Set (rationalPoints H), IsCompact K ∧
    ∀ p : Regular φ, (S.tests s).eval p y ≠ 0 → E.meets K p := by
  obtain ⟨f, rfl⟩ := (S.tests s).kernel.mkQ_surjective y
  let g : E.testSpace S.χ := f
  obtain ⟨K, hK, hg⟩ := g.property.2.2
  refine ⟨K, hK, ?_⟩
  intro p ne
  by_contra hn
  apply ne
  change (∑ q ∈ (S.representatives p).reps, S.normalized s q) g = 0
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  have hz : E.restriction S.χ S.action q (S.projection q) g = 0 := by
    funext t
    induction t using Quotient.inductionOn with
    | _ x =>
      change g.val (S.action.act x q.val) = 0
      by_contra h
      exact hn ⟨q, (S.representatives p).stable q hq, x,
        S.action.projects x q.val ▸ hg _ h⟩
  change sqrtDiscriminant θ (E.project q.val) •
    (∫ t, E.restriction S.χ S.action q (S.projection q) g t ∂(S.measures q).ν) = 0
  simp [hz]

theorem eval_covariance [CharZero F] (cov : StableCovarianceStatement.{u}) (coh : S.Coherent)
    (p q : Regular φ) (c : rationalPoints E.C.toGrp)
    (h : geometricConjugate φ (E.includeCenter c * p.val) q.val) (y : (S.tests s).Q) :
    (S.tests s).eval q y = ((S.χ c)⁻¹ : ℂˣ).val * (S.tests s).eval p y := by
  obtain ⟨f, rfl⟩ := (S.tests s).kernel.mkQ_surjective y
  exact DFunLike.congr_fun (cov H J θ φ E S coh s p q c h (S.representatives p)
    (S.representatives q)) f

end Stable
end Langlands.Endoscopy.SimultaneousTransfer
