import Langlands.Algebra.ComplexifiedLieSubalgebra
import Langlands.Algebra.ComplexLieExtension
import Langlands.Algebra.HarishChandra.SplitCartanOfReductiveStatement
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Representation.RealReductive.LieAlgebraCentralRadical

/-! # Cartan parameters for normalized parabolic induction -/

open scoped TensorProduct

noncomputable section

namespace Langlands.RealReductive

open Langlands.Algebra
open Langlands.Algebra.HarishChandra
open Langlands.Algebra.LieCentralRadical

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The complexification of a real reductive group Lie algebra has central radical. -/
theorem RealReductiveGroup.hasCentralRadical_complexLieAlgebra (R : RealReductiveGroup 𝔸 G) :
    LieAlgebra.HasCentralRadical ℂ R.complexLieAlgebra := by
  have := R.hasCentralRadical_lieAlgebra
  exact hasCentralRadical_baseChange_restrictScalars (k := ℝ) (F := ℝ) (K := ℂ)
    (L := R.lieAlgebra)

/-- A real Cartan gives a split Cartan in the complexified Lie algebra. -/
theorem RealReductiveGroup.isSplitCartan_complexified (R : RealReductiveGroup 𝔸 G)
    (splitCartan : SplitCartanOfReductiveStatement.{u})
    (H : LieSubalgebra ℝ R.lieAlgebra) (hH : R.IsCartanSubalgebra H) :
    IsSplitCartan (complexifiedLieSubalgebra H) := by
  have := R.hasCentralRadical_complexLieAlgebra
  exact splitCartan R.complexLieAlgebra _ (isCartanSubalgebra_complexified H hH)

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra} {H : LieSubalgebra ℝ R.lieAlgebra}
  (e : (P.splitPart × T) ≃ₗ[ℝ] H) (Λσ : complexifiedLieSubalgebra T →ₗ[ℂ] ℂ)

/-- The combined parameter extends the split exponent and the parameter
on the Cartan of the zero Levi. -/
def inductionParameter (ν : P.ComplexDual) : complexifiedLieSubalgebra H →ₗ[ℂ] ℂ :=
  let tIncl : T →ₗ[ℝ] complexifiedLieSubalgebra T :=
    ((complexifiedLieSubalgebraEquiv T).toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
      (TensorProduct.mk ℝ ℂ T 1)
  let μ : P.splitPart × T →ₗ[ℝ] ℂ :=
    (ν : P.splitPart →ₗ[ℝ] ℂ).comp (LinearMap.fst ℝ P.splitPart T) +
      ((Λσ.restrictScalars ℝ).comp tIncl).comp (LinearMap.snd ℝ P.splitPart T)
  (ComplexLieExtension.linear (μ.comp e.symm.toLinearMap)).comp
    (complexifiedLieSubalgebraEquiv H).symm.toLinearEquiv.toLinearMap

@[simp]
theorem inductionParameter_apply (ν : P.ComplexDual) (a : P.splitPart) (t : T) :
    P.inductionParameter e Λσ ν (complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (a, t))) =
      Λσ (complexifiedLieSubalgebraEquiv T (1 ⊗ₜ[ℝ] t)) + ν a := by
  simp only [inductionParameter, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_apply, ComplexLieExtension.linear_tmul,
    one_smul, LinearEquiv.symm_apply_apply, LinearMap.add_apply,
    LinearMap.snd_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply]
  exact add_comm _ _

/-- Equality of parameter values on the real Cartan sum determines the
split exponent. -/
theorem inductionExponent_eq {Λ : complexifiedLieSubalgebra H →ₗ[ℂ] ℂ}
    {ν₁ ν₂ : P.ComplexDual}
    (h₁ : ∀ (a : P.splitPart) (t : T),
      Λ (complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (a, t))) =
        Λσ (complexifiedLieSubalgebraEquiv T (1 ⊗ₜ[ℝ] t)) + ν₁ a)
    (h₂ : ∀ (a : P.splitPart) (t : T),
      Λ (complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (a, t))) =
        Λσ (complexifiedLieSubalgebraEquiv T (1 ⊗ₜ[ℝ] t)) + ν₂ a) :
    ν₁ = ν₂ := by
  apply LinearMap.ext
  intro a
  exact add_left_cancel ((h₁ a 0).symm.trans (h₂ a 0))

/-- At most one split exponent agrees with each element of a Weyl orbit,
for a fixed inducing parameter. -/
theorem inductionExponent_fibre (Λ : complexifiedLieSubalgebra H →ₗ[ℂ] ℂ)
    [Finite (absoluteWeylGroup (complexifiedLieSubalgebra H))] :
    let agrees (Ξ : complexifiedLieSubalgebra H →ₗ[ℂ] ℂ) (ν : P.ComplexDual) :=
      ∀ (a : P.splitPart) (t : T), Ξ (complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (a, t))) =
        Λσ (complexifiedLieSubalgebraEquiv T (1 ⊗ₜ[ℝ] t)) + ν a
    let fibre : Set P.ComplexDual := {ν | ∃ s : absoluteWeylGroup (complexifiedLieSubalgebra H),
      agrees (s.1 Λ) ν}
    (∀ s : absoluteWeylGroup (complexifiedLieSubalgebra H), {ν | agrees (s.1 Λ) ν}.Subsingleton) ∧
      fibre.Finite ∧ Nat.card fibre ≤ Nat.card (absoluteWeylGroup (complexifiedLieSubalgebra H)) := by
  intro agrees fibre
  have hsingle (s : absoluteWeylGroup (complexifiedLieSubalgebra H)) :
      {ν | agrees (s.1 Λ) ν}.Subsingleton :=
    fun _ h₁ _ h₂ => P.inductionExponent_eq e Λσ h₁ h₂
  classical
  let f : fibre → absoluteWeylGroup (complexifiedLieSubalgebra H) :=
    fun ν => Exists.choose (show ∃ s, agrees (s.1 Λ) ν from ν.property)
  have hf (ν : fibre) : agrees ((f ν).1 Λ) ν := Exists.choose_spec ν.property
  have hinj : Function.Injective f := by
    intro ν₁ ν₂ h
    exact Subtype.ext (hsingle (f ν₁) (hf ν₁) (h.symm ▸ hf ν₂))
  exact ⟨hsingle, Set.finite_coe_iff.mp (Finite.of_injective f hinj),
    Nat.card_le_card_of_injective f hinj⟩

end ParabolicPair

end Langlands.RealReductive
