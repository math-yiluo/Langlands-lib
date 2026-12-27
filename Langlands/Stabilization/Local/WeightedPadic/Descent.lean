import Langlands.Stabilization.Local.WeightedPadic.PaleyWienerRealization
import Langlands.Stabilization.Local.Schwartz.FourierSeries
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeights

/-! # Descent along an induced orbit and its Fourier expansion -/

noncomputable section
open Classical MeasureTheory
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GMFamily Spectral Schwartz TraceFormula.Ordinary.WeightedCharacter

universe v k l r

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type k} (F : InducedOrbit.{v,k,l} Λ V)
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  (R : Finset B) (a b : Submodule ℝ B)

/-- At a fixed test, identify the induced character and the constant-term characters
with the induced and face values of a common scalar chamber family in general position. -/
def ChamberValues (ξ : B) (S : Set (RealTorus F.lattice)) (J : V → ℂ)
    (K : ↥(leviSpaces R a) → RealTorus F.lattice → ℂ) : Prop :=
  ∀ ν ∈ S, ∃ c : Finset B → StrongDual ℝ a → ℂ, IsFamilyGerm R a c ∧
    HasWeight R b (inducedFamily R b a c) (J (F.induce ν)) ∧
    ∀ L : ↥(leviSpaces R a), dDescent b (centralSpace R) a L.val ≠ 0 →
      faceWeight R a c (descentSection R b (centralSpace R) ξ L.val) = K L ν

/-- Realization of the height lattice inside `a`, with the kernel conditions of the
orthogonal projections onto the two larger Levi spaces. -/
def HeightProjections (Y : F.lattice →+ B)
    {A : ↥(leviSpaces R a) → Type l} [∀ L, AddCommGroup (A L)]
    (q' : ∀ L, F.lattice →+ A L) : Prop :=
  Function.Injective Y ∧ (∀ y, Y y ∈ a) ∧
    (∀ y, F.q y = 0 → Y y ∈ bᗮ) ∧
    ∀ L y, q' L y = 0 → Y y ∈ L.valᗮ

/-- Waldspurger §5.4(iv) from the chamber identifications, followed by the passage
to the absolutely summable series used in §6.4 (8). -/
def DescentStatement : Prop :=
  ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {V : Type k} (F : InducedOrbit.{v,k,l} Λ V)
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (R : Finset B) (a b : Submodule ℝ B) (ξ : B)
    (S : Set (RealTorus F.lattice)) (J : V → ℂ)
    (K : ↥(leviSpaces R a) → RealTorus F.lattice → ℂ),
    IsRootSet R → IsLeviSpace R a → IsLeviSpace R b → b ≤ a →
    ξ ∈ a ⊓ bᗮ → CentreReduction.IsGenericOffset R b (centralSpace R) a ξ →
    Dense S → Continuous (fun ν => J (F.induce ν)) → (∀ L, Continuous (K L)) →
    ChamberValues F R a b ξ S J K →
    let d := fun L : ↥(leviSpaces R a) => (dDescent b (centralSpace R) a L.val : ℂ)
    (∀ ν, J (F.induce ν) = ∑ L, d L * K L ν) ∧
    ∀ (σ : Measure (RealTorus F.lattice)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
      (Y : F.lattice →+ B) {A : ↥(leviSpaces R a) → Type l} [∀ L, AddCommGroup (A L)]
      (q' : ∀ L, F.lattice →+ A L),
      HeightProjections F R a b Y q' → (∀ L, TorusSmooth (K L)) →
      (∀ L, d L ≠ 0 → (q' L '' Function.support (torusCoefficient σ (K L))).Finite) →
      (∀ L, d L ≠ 0 → Function.Injective fun y => (F.q y, q' L y)) ∧
      (∀ L, RapidlyDecreasing (torusCoefficient σ (K L)) ∧
        Summable fun y => ‖torusCoefficient σ (K L) y‖) ∧
      (∀ ν, J (F.induce ν) =
        ∑ L, d L * ∑' y, torusCoefficient σ (K L) y * phase y ν) ∧
      Nonempty (F.DescentSeries J)

end Langlands.Stabilization.Local.WeightedPadic
