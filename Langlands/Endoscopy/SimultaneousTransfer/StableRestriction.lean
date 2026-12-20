import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryLevi
import Langlands.Endoscopy.SimultaneousTransferQuotient

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {F : Type u} [Field F] {H J M N : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {σ : M ≅ M} {ψ : N ≅ N}


/-- A central translate in the Levi uses the identical measure on the
projected neutral centralizer. -/
def Stable.CentralMeasures {B : Auxiliary σ ψ} (T : Stable B) : Prop :=
  ∀ (p q : Regular ψ) (z : Subgroup.center (rationalPoints N)), z.val * p.val = q.val →
    ∃ e : neutralPoints (T.projection p).i ≃ₜ* neutralPoints (T.projection q).i,
      (∀ a, (e a).val = a.val) ∧ MeasurePreserving e (T.measures p).dh (T.measures q).dh

/-- The Levi representatives of a common regular stable class are also
representatives in the ambient space. -/
def StableClassRestrictionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J M N : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (σ : M ≅ M) (ψ : N ≅ N)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (L : AuxiliaryLevi E B)
    (p : L.up.regular) (R : StableRepresentatives ψ p.val),
    ∃ Q : StableRepresentatives φ (L.up.ambient p), ∃ e : ↥R.reps ≃ ↥Q.reps,
      ∀ r, L.up.chart.j r.val.val = (e r).val.val

/-- Common regular stable orbital integrals detect the Levi quotient. -/
def StableSeparationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J M N : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    [IsAffineHom M.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (σ : M ≅ M) (ψ : N ≅ N)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (L : AuxiliaryLevi E B)
    (T : Stable B), T.Coherent → T.CentralMeasures →
    ∀ (k : T.Converges) (g : B.testSpace T.χ),
      (∀ p : L.up.regular, (T.tests k).orbital p.val g = 0) → g ∈ (T.tests k).kernel

namespace StableRestriction
variable [CharZero F] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom]
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} (L : AuxiliaryLevi E B)
  {S : Stable E} {T : Stable B} (h : S.Converges) (k : T.Converges)

/-- Compare stable orbital forms by summing the individual comparisons on
one common transversal. -/
theorem evaluation (coh : S.Coherent) (cov : StableCovarianceStatement.{u})
    (classes : StableClassRestrictionStatement.{u}) (p : L.up.regular)
    (f : E.testSpace S.χ) (g : B.testSpace T.χ)
    (individual : ∀ r : L.up.regular, T.normalized k r.val g = S.normalized h (L.up.ambient r) f) :
    (T.tests k).orbital p.val g = (S.tests h).orbital (L.up.ambient p) f := by
  let x := L.up.ambient p
  let R := T.representatives p.val
  obtain ⟨Q, e, he⟩ := classes H J M N θ φ σ ψ E B L p R
  have st : geometricConjugate φ (E.includeCenter 1 * x.val) x.val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have rep := cov H J θ φ E S coh h x x 1 st Q (S.representatives x)
  simp only [map_one, inv_one, Units.val_one, one_smul] at rep
  change (∑ r ∈ R.reps, T.normalized k r) g =
    (∑ s ∈ (S.representatives x).reps, S.normalized h s) f
  rw [rep, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_attach, ← Finset.sum_attach Q.reps]
  apply Finset.sum_equiv e (by simp)
  intro r _
  have hr : r.val ∈ L.up.regular := by
    change Nonempty (RegularModel φ (L.up.chart.j r.val.val))
    rw [he]
    exact (e r).val.property
  have eq : L.up.ambient ⟨r.val, hr⟩ = (e r).val := Subtype.ext (he r)
  exact (individual ⟨r.val, hr⟩).trans (by rw [eq])

omit [IsAffineHom H.X.hom] in
/-- Stable quotient classes are determined on the common regular set. -/
theorem eq_of_eval (coh : T.Coherent) (central : T.CentralMeasures)
    (sep : StableSeparationStatement.{u}) {x y : (T.tests k).Q}
    (he : ∀ p : L.up.regular, (T.tests k).eval p.val x = (T.tests k).eval p.val y) : x = y := by
  obtain ⟨f, rfl⟩ := (T.tests k).kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := (T.tests k).kernel.mkQ_surjective y
  change (T.tests k).classOf f = (T.tests k).classOf g
  rw [← LinearMap.sub_mem_ker_iff, Tests.ker_classOf]
  apply sep H J M N θ φ σ ψ E B L T coh central k
  intro p
  rw [map_sub, sub_eq_zero]
  exact he p

/-- The lifted integral induces the unique stable quotient restriction with
the required evaluations on common regular points. -/
theorem descent (coh : S.Coherent) (cohT : T.Coherent) (central : T.CentralMeasures)
    (character : L.SameCharacter S T) (measures : L.Measures S T)
    (cov : StableCovarianceStatement.{u}) (classes : StableClassRestrictionStatement.{u})
    (torus : AuxiliaryTorusStatement.{u}) (jac : LeviJacobianStatement.{u})
    (disc : LeviDiscriminantStatement.{u}) (orbit : AuxiliaryOrbitStatement.{u})
    (test : AuxiliaryTestStatement.{u}) (sep : StableSeparationStatement.{u}) :
    ∃! A : (S.tests h).Q →ₗ[ℂ] (T.tests k).Q,
      (∀ (p : L.up.regular) x,
        (T.tests k).eval p.val (A x) = (S.tests h).eval (L.up.ambient p) x) ∧
      ∀ f : E.testSpace S.χ, ∃ g : B.testSpace T.χ,
        (∀ y, g.val y = L.constant S f y) ∧ A ((S.tests h).classOf f) = (T.tests k).classOf g := by
  obtain ⟨C, hc, _⟩ := test H J M N θ φ σ ψ E B L S T character
  have ev (p : L.up.regular) (f : E.testSpace S.χ) :
      (T.tests k).orbital p.val (C f) = (S.tests h).orbital (L.up.ambient p) f :=
    evaluation L h k coh cov classes p f (C f) (fun r =>
      orbit torus jac disc H J M N θ φ σ ψ E B L S T character measures h k r f (C f) (hc f))
  let A : (S.tests h).Test →ₗ[ℂ] (T.tests k).Q := (T.tests k).classOf.comp C
  have ker : (S.tests h).kernel ≤ LinearMap.ker A := by
    intro f hf
    change C f ∈ LinearMap.ker (T.tests k).classOf
    rw [Tests.ker_classOf]
    apply sep H J M N θ φ σ ψ E B L T cohT central k
    intro p
    refine (ev p f).trans ?_
    exact (iInf_le (fun i => LinearMap.ker ((S.tests h).orbital i)) (L.up.ambient p) :
      (S.tests h).kernel ≤ _) hf
  let D := (S.tests h).kernel.liftQ A ker
  have eval : ∀ (p : L.up.regular) x, (T.tests k).eval p.val (D x) =
      (S.tests h).eval (L.up.ambient p) x := by
    intro p x
    obtain ⟨f, rfl⟩ := (S.tests h).kernel.mkQ_surjective x
    exact ev p f
  refine ⟨D, ⟨eval, fun f => ⟨C f, hc f, rfl⟩⟩, ?_⟩
  intro D' hD'
  apply LinearMap.ext
  intro x
  apply eq_of_eval L k cohT central sep
  intro p
  exact (hD'.1 p x).trans (eval p x).symm

end StableRestriction
end Langlands.Endoscopy.SimultaneousTransfer
