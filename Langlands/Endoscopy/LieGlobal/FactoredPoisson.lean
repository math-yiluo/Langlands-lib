import Langlands.Endoscopy.LieGlobal.StablePoisson

/-! # One volume per stable class on both sides of Poisson summation -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.RankinSelbergGlobal GroupScheme Weighted.RationalLie

universe u

section

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {I : Type u} (r : I → Additive (lieKernel G k))

local notation "L" => AlgebraicClosure k

/-- A common choice of measures on all rational classes above the given bases. -/
abbrev ClassMeasures :=
  ∀ i, ∀ d : LieClasses L (r i), LieOrbitalMeasures (classVector L (r i) d)

/-- Each inner sum uses only orbital integrals. Each outer term carries
the volume of the base centralizer. -/
def HasFactoredSum (M : ∀ i, LieOrbitalMeasures (r i)) (N : ClassMeasures r)
    (f : Additive (lieKernel G (Adeles k)) → ℂ) (s : ℂ) : Prop :=
  (∀ i d, (N i d).Converges f) ∧
  (∀ i, Summable (fun d => (N i d).integral f)) ∧
  HasSum (fun i => (((M i).rational Set.univ).toReal : ℂ) * ∑' d, (N i d).integral f) s

end

/-- For any regular indexing set covering both supports, the two sums
admit common measures and converge to the same theta integral. -/
def FactoredPoissonStatement : Prop :=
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
      (∀ X ∈ U, RegularTorus X) ∧
      (∃ (I : Type u) (_ : Countable I) (r : I → Additive (lieKernel G k)), StableBases K U r) ∧
      ∀ P : Set (Additive (lieKernel G k)), U ⊆ P → (∀ X ∈ P, RegularTorus X) →
      ∀ {I : Type u} (r : I → Additive (lieKernel G k)), StableBases K P r →
        (∀ i, Nonempty (LieOrbitalMeasures (r i))) ∧
        ∀ M : ∀ i, LieOrbitalMeasures (r i),
          (∃ N : ClassMeasures r, ∀ i d,
            (N i d).rational Set.univ = (M i).rational Set.univ ∧
            ∃ E : adelicLieStabilizer (r i) ≃ₜ* adelicLieStabilizer (classVector K (r i) d),
              (N i d).stabilizer = (M i).stabilizer.map E ∧
              ∀ x : adelicLieStabilizer (r i), x.val ∈ principalLieStabilizer (r i) ↔
                (E x).val ∈ principalLieStabilizer (classVector K (r i) d)) ∧
          (∀ i, (∃ X ∈ U, X ∈ LieKernel.stable G K (r i)) →
            0 < ((M i).rational Set.univ).toReal) ∧
          ∀ N : ClassMeasures r,
            (∀ i d, (N i d).rational Set.univ = (M i).rational Set.univ) →
            HasFactoredSum r M N f s ∧ HasFactoredSum r M N F s

end Langlands.Endoscopy.LieGlobal
