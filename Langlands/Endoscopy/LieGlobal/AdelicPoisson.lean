import Langlands.Endoscopy.LieGlobal.FactoredPoisson

/-! # Grouping rational Lie orbital integrals by adelic conjugacy -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.RankinSelbergGlobal GroupScheme Weighted.RationalLie

universe u

section
variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

/-- Full adelic conjugacy of diagonal rational vectors. -/
def adelicLieOrbits (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    Setoid (Additive (lieKernel G k)) where
  r X Y := ∃ g : AdelicGroupPoints k G,
    adjoint G (Adeles k) g (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) X) =
      lieKernelMapLinear G (Algebra.ofId k (Adeles k)) Y
  iseqv := {
    refl := fun X => ⟨1, by rw [map_one]; rfl⟩
    symm := by
      rintro X Y ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← hg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    trans := by
      rintro X Y Z ⟨g, hg⟩ ⟨h, hh⟩
      exact ⟨h * g, by rw [map_mul, Module.End.mul_apply, hg, hh]⟩ }

variable [LocallyOfFiniteType G.X.hom] (X : Additive (lieKernel G k))
local notation "K" => AlgebraicClosure k

/-- The adelic classes in the stable orbit of `X` that meet the rational locus. -/
abbrev AdelicClasses :=
  Quotient (Setoid.comap (classVector K X) (adelicLieOrbits G))

/-- Localization of a rational orbit as a full adelic orbit. -/
def adelicClass : LieClasses K X → AdelicClasses X :=
  Quotient.mk (Setoid.comap (classVector K X) (adelicLieOrbits G))

/-- Rational conjugacy classes above one adelic orbit. -/
abbrev rationalFibre (a : AdelicClasses X) := (adelicClass X) ⁻¹' {a}

variable {I : Type u} (r : I → Additive (lieKernel G k))
  (M : ∀ i, LieOrbitalMeasures (r i)) (N : ClassMeasures r)
  (f : Additive (lieKernel G (Adeles k)) → ℂ)

/-- A single orbital integral multiplied by the size of its rational fibre. -/
def adelicSummand (i : I) (a : AdelicClasses (r i)) : ℂ :=
  (Nat.card (rationalFibre (r i) a) : ℂ) * (N i a.out).integral f

/-- The inner and outer sums converge. The unweighted integral is constant
on each fibre and every fibre with nonzero integral is finite. -/
def HasAdelicSum (s : ℂ) : Prop :=
  (∀ i d, (N i d).Converges f) ∧
  (∀ i (a : AdelicClasses (r i)) d, adelicClass (r i) d = a →
    (N i d).integral f = (N i a.out).integral f) ∧
  (∀ i (a : AdelicClasses (r i)), (N i a.out).integral f ≠ 0 →
    Finite (rationalFibre (r i) a)) ∧
  (∀ i, HasSum (adelicSummand r N f i) (∑' d, (N i d).integral f)) ∧
  HasSum (fun i => (((M i).rational Set.univ).toReal : ℂ) *
    ∑' a, adelicSummand r N f i a) s

end

/-- The two Poisson series after collecting all rational representatives
of each full adelic orbit, with common stabilizer volumes. -/
def AdelicPoissonStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n) (B : RationalGL k n), IsInvariantGram c B →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ f, IsLieSchwartz c f → HasEllipticProjection f →
      HasEllipticProjection (lieFourier c B ψ f) →
      let F := lieFourier c B ψ f
      let s := ∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G
      let U := contributing f ∪ contributing F
      let K := AlgebraicClosure k
      ∀ P : Set (Additive (lieKernel G k)), U ⊆ P → (∀ X ∈ P, RegularTorus X) →
      ∀ {I : Type u} (r : I → Additive (lieKernel G k)), StableBases K P r →
      ∀ (M : ∀ i, LieOrbitalMeasures (r i)) (N : ClassMeasures r),
        (∀ i d, (N i d).rational Set.univ = (M i).rational Set.univ) →
        HasAdelicSum r M N f s ∧ HasAdelicSum r M N F s

end Langlands.Endoscopy.LieGlobal
