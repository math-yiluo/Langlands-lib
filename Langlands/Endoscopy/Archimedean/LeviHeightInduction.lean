import Langlands.Endoscopy.Archimedean.TwistedParabolicInduction
import Langlands.Endoscopy.Archimedean.LiftTwist

/-! # Height twists on the inducing twisted Levi -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w y

/-- Pair the height on the full Levi with the complex parameter and
restrict to the split component. -/
def Height.leviShift {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    {Y : Type y} {C : TwistedSpace P.leviSubgroup Y} {n : ℕ} (H : Height C n) :
    PW.Parameter n →ₗ[ℂ] P.ComplexDual where
  toFun z :=
    let f : P.splitPart →+ ℂ := {
      toFun Z := ∑ i, z i * H.group (P.splitPartExp Z) i
      map_zero' := by
        have h : H.group 1 = 0 := by simpa using (H.mul 1 1).symm
        simp [P.splitPartExp_zero, h]
      map_add' Z Z' := by simp [P.splitPartExp_add, H.mul, mul_add, Finset.sum_add_distrib] }
    (f.toRealLinearMap (by
      change Continuous fun Z : P.splitPart => ∑ i, z i * H.group (P.splitPartExp Z) i
      exact continuous_finsetSum _ fun i _ => continuous_const.mul
        ((PiLp.continuous_apply 2 _ i).comp (H.continuous.comp P.continuous_splitPartExp)))).toLinearMap
  map_add' z t := by
    apply DFunLike.ext
    intro Z
    change ∑ i, (z i + t i) * H.group (P.splitPartExp Z) i =
      (∑ i, z i * H.group (P.splitPartExp Z) i) + ∑ i, t i * H.group (P.splitPartExp Z) i
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' a z := by
    apply DFunLike.ext
    intro Z
    change ∑ i, (a * z i) * H.group (P.splitPartExp Z) i =
      a * ∑ i, z i * H.group (P.splitPartExp Z) i
    simp only [mul_assoc, Finset.mul_sum]

/-- All complex height twists preserve the inducing representation on the
zero Levi and shift the split action. Imaginary twists admit unitary twisted
induction through the fixed parabolic. -/
def LeviHeightInductionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} [TopologicalSpace X] {Y : Type y}
    (P : ParabolicPair R) (B : TwistedSpace G X) (C : TwistedSpace P.leviSubgroup Y)
    (ι : Y → X) (ω : G →* ℂ), B.IsTopological → IsTwistedParabolic P B C ι → UnitaryCharacter ω →
    ∀ (σ : OmegaRepresentation.{u,y,w} C (ω.comp P.leviSubgroup.subtype)) (ν : P.ComplexDual),
      σ.IsUnitary → (∀ Z, (ν Z).re = 0) →
      (∀ Z x, σ.ordinary.action (P.splitPartExp Z) x = Complex.exp (ν Z) • x) →
      ∀ {n : ℕ} (H : Height C n),
      let τ := fun z : PW.Parameter n => σ.modify (H.twist (ω.comp P.leviSubgroup.subtype) z)
      let η := fun z => ν + H.leviShift P z
      (∀ z, (τ z).ordinary.restrictToZeroLevi P = σ.ordinary.restrictToZeroLevi P ∧
        ∀ Z x, (τ z).ordinary.action (P.splitPartExp Z) x = Complex.exp (η z Z) • x) ∧
      ∀ t : PW.imaginary n, (τ t).IsUnitary ∧ (∀ Z, (η t Z).re = 0) ∧
        ∀ δ : X, let π := P.normalizedInduction ((τ t).ordinary.restrictToZeroLevi P) (η t)
          ∃! T : TwistedIntertwiner B ω π δ, IsTwistedInduction P B ι ω (τ t) (η t) T

end Langlands.Endoscopy.Archimedean
