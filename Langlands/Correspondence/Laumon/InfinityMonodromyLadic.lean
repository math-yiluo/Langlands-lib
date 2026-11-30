import Langlands.Correspondence.Laumon.FourierRanks
import Langlands.Correspondence.Laumon.CompletionLisse

/-!
# The local monodromy at `∞` is a continuous ℓ-adic representation with a finite model

For a bounded constructible complex `K` on the affine line over a field `k`, the local monodromy
`infinityMonodromy k ℓ K n = (𝓗ⁿK)_{η_∞}` of `Langlands.Correspondence.Laumon.FourierRanks` is a
continuous representation of `Gal(k((1/x))^sep/k((1/x)))` (`IsLadicContinuous`) defined over a
finite extension of `ℚ_ℓ` (`IsLadicDefinedOverFiniteExtension`). `InfinityMonodromyLadicStatement`
states both properties for all `k`, `ℓ`, `K` and `n`; `infinityMonodromy_ladic` proves it.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open LocalNumerical

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The absolute Galois group of `k((1/x))` is compact. -/
theorem compactSpace_laurentSeriesGalois :
    CompactSpace Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k) :=
  (fieldGaloisToAut_isHomeomorph (LaurentSeries k)
    (SeparableClosure (LaurentSeries k))).homeomorph.symm.compactSpace

/-- **Continuity of the local monodromy at `∞`.** -/
theorem isLadicContinuous_infinityMonodromy
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    IsLadicContinuous ℓ (infinityMonodromy k ℓ K n) := by
  unfold infinityMonodromy
  split_ifs with h
  · exact IsLadicContinuous.of_equiv ℓ (endCompletionMonodromyEquiv k ℓ ⟨_, h⟩).symm
      (isLadicContinuous_fieldMonodromyRepresentation ℓ
        (fieldGaloisToAut_isHomeomorph _ _).continuous _)
  · exact (isLadicContinuous_iff ℓ _).2 fun φ v =>
      (continuous_const : Continuous fun _ : Gal(SeparableClosure (LaurentSeries k)/
        LaurentSeries k) => φ v).congr fun _ => rfl

/-- **Finite model of the local monodromy at `∞`.** -/
theorem isLadicDefinedOverFiniteExtension_infinityMonodromy
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    IsLadicDefinedOverFiniteExtension ℓ (infinityMonodromy k ℓ K n) := by
  have := compactSpace_laurentSeriesGalois k
  exact (isLadicContinuous_infinityMonodromy k ℓ K n).isLadicDefinedOverFiniteExtension ℓ

/-- **The local monodromy at `∞` is ℓ-adic.** For every field `k`, every prime `ℓ`, every bounded
constructible complex `K` on the affine line over `k` and every degree `n`, the local monodromy
`(𝓗ⁿK)_{η_∞}` is a continuous representation of `Gal(k((1/x))^sep/k((1/x)))` defined over a finite
extension of `ℚ_ℓ`. -/
def InfinityMonodromyLadicStatement : Prop :=
  ∀ (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ),
    IsLadicContinuous ℓ (infinityMonodromy k ℓ K n) ∧
      IsLadicDefinedOverFiniteExtension ℓ (infinityMonodromy k ℓ K n)

theorem infinityMonodromy_ladic : InfinityMonodromyLadicStatement.{u} :=
  fun k _ ℓ _ K n => ⟨isLadicContinuous_infinityMonodromy k ℓ K n,
    isLadicDefinedOverFiniteExtension_infinityMonodromy k ℓ K n⟩

end Langlands.Henniart.Laumon
