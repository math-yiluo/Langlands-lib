import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagCharacter

/-! # Ordinary and twisted stabilizer tests on complete flags -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory
  SmoothModel SmoothModel.WeylLift SmoothModel.Component
open scoped NNReal

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem SmoothModel.WeylLift.actTwisted_split
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
    {P Q : ParabolicPair R} (w : WeylLift P Q)
    {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸} {θ : P.splitPart ≃ₗ[ℝ] Q.splitPart}
    (hτ : ParabolicPair.InverseTwist τ s θ)
    {π : HilbertRepresentation.{v,b} P.leviSubgroup} {t : P.ComplexDual} (ht : SplitAction π t) :
    SplitAction (w.actTwisted hτ π) (t.comp (θ.trans w.split).toLinearMap) := by
  intro X x
  have e : w.twistedLevi hτ (P.splitPartExp X) = w.leviConjugation (Q.splitPartExp (θ X)) := by
    apply congrArg w.leviConjugation
    exact Subtype.ext (hτ.splitPartExp X)
  change π.action (w.twistedLevi hτ (P.splitPartExp X)) x = _
  rw [e]
  exact w.actFull_split ht (θ X) x

namespace ClassicalForm.FlagPair

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  {t : P.pair.ComplexDual}

section

variable (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary) (ht : SplitAction π t)

/-- The zero Levi character, with the split exponent removed. -/
def zeroCharacter : P.pair.zeroLeviSubgroup →ₜ* ℂ :=
  (P.flagCharacter hl hi hu).comp
    ⟨Subgroup.inclusion (fun _ hx => hx.1), continuous_subtype_val.subtype_mk _⟩

include hl hi hu ht

theorem ordinary_iff (w : WeylLift P.pair P.pair) :
    π.IsEquivalent (w.actFull π) ↔ w.parameter t = t ∧
      ∀ m, P.zeroCharacter hl hi hu (w.levi m) = P.zeroCharacter hl hi hu m := by
  refine (P.equivalent_iff_zero_and_split hl hi hu ht w.leviConjugation (w.actFull_split ht)).trans ?_
  apply and_congr_right
  intro _
  apply forall_congr'
  intro m
  have e : w.leviConjugation ⟨m,m.property.1⟩ = ⟨w.levi m,(w.levi m).property.1⟩ :=
    Subtype.ext (w.conjM m).symm
  rw [e]
  rfl

theorem twisted_iff {Q : ParabolicPair R} (w : WeylLift P.pair Q) {τ : G ≃* G}
    {s : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] Q.splitPart} (hτ : ParabolicPair.InverseTwist τ s θ) :
    π.IsEquivalent (w.actTwisted hτ π) ↔ t.comp (θ.trans w.split).toLinearMap = t ∧
      ∀ m, P.zeroCharacter hl hi hu (w.levi (hτ.zeroMap m)) = P.zeroCharacter hl hi hu m := by
  refine (P.equivalent_iff_zero_and_split hl hi hu ht (w.twistedLevi hτ)
    (w.actTwisted_split hτ ht)).trans ?_
  apply and_congr_right
  intro _
  apply forall_congr'
  intro m
  have e : w.twistedLevi hτ ⟨m,m.property.1⟩ =
      ⟨w.levi (hτ.zeroMap m),(w.levi (hτ.zeroMap m)).property.1⟩ :=
    Subtype.ext (w.conjM (hτ.zeroMap m)).symm
  rw [e]
  rfl

end

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {D : RootSpectrum P.pair} {cells : CompactLabel P.pair → JacquetCell U}
  [MeasurableSpace P.pair.zeroLevi.zeroGroup] [BorelSpace P.pair.zeroLevi.zeroGroup]
  {μ : Measure P.pair.zeroLevi.zeroGroup} (d : InducingDatum π t μ) (s : D.FlagCharts (onZero π) cells χ)
  (h : CuspidalJacquetExistence.{u,v,b}) {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} {j : CompactLabel P.pair}

include hl d s h

theorem ordinary_of_character (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (r : D.RealTrace a c hc ⟨P.pair,w,hk⟩) (ht : w.parameter t = t)
    (hm : ∀ m, P.zeroCharacter hl d.irreducible d.unitary (w.levi m) =
      P.zeroCharacter hl d.irreducible d.unitary m) :
    ∃! A, D.FlagComparison π cells χ t a c hc ⟨P.pair,w,hk⟩ A :=
  P.ordinary_comparison hl d s h w hk r ((P.ordinary_iff hl d.irreducible d.unitary d.scalar w).mpr ⟨ht,hm⟩)

theorem twisted_of_character (r : D.RealTrace a c hc j) {τ : G ≃* G}
    {ι : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ ι θ)
    (ht : t.comp (θ.trans j.lift.split).toLinearMap = t)
    (hm : ∀ m, P.zeroCharacter hl d.irreducible d.unitary (j.lift.levi (hτ.zeroMap m)) =
      P.zeroCharacter hl d.irreducible d.unitary m) :
    ∃! A, D.FlagComparison π cells χ t a c hc j A :=
  P.twisted_comparison hl d s h r hτ
    ((P.twisted_iff hl d.irreducible d.unitary d.scalar j.lift hτ).mpr ⟨ht,hm⟩)

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
