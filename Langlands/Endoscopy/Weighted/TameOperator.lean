import Langlands.Endoscopy.Weighted.TameGrading

/-! # Tame automorphisms in residue and uniformizer coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon IsLocalRing

universe u v

/-- First act on the unramified coefficients and then on the roots of the
uniformizer. The second coordinate gives the ratios on those roots. -/
@[ext] structure TameOperator (k : Type v) [Field k] where
  gamma : Gal(AlgebraicClosure k/k)
  zeta : TameRoots (AlgebraicClosure k) (ringChar k)

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

/-- The canonical inclusion into the generated extension. -/
def TameFrame.fromUnramified (B : TameFrame A) : inertiaFixedField F →ₐ[F] B.tameField :=
  IntermediateField.inclusion le_sup_left

/-- The chosen root viewed inside the generated extension. -/
def TameFrame.rootElement (B : TameFrame A) (e : TameIndex (ringChar k)) : B.tameField :=
  ⟨B.root e, (le_sup_right : IntermediateField.adjoin F (Set.range B.root) ≤ B.tameField)
    (IntermediateField.subset_adjoin F _ ⟨_, rfl⟩)⟩

namespace TameOperator

variable (τ : TameOperator k)

/-- The inertia multiplier on the coefficient of depth `r`. At a depth
outside the tame value group the graded quotient vanishes. -/
def multiplier (r : ℚ) : AlgebraicClosure k :=
  if hr : ¬ ringChar k ∣ r.den then τ.zeta.component (tameDen r hr) ^ r.num else 1

/-- The action on an individual graded line, extended to all rational indices. -/
def onGrade (r : ℚ) : AlgebraicClosure k →ₗ[ℤ] AlgebraicClosure k :=
  τ.multiplier r • τ.gamma.toRingEquiv.toAddEquiv.toAddMonoidHom.toIntLinearMap

omit [Finite k] in
theorem onGrade_apply (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k) :
    τ.onGrade r z = τ.zeta.component (tameDen r hr) ^ r.num * τ.gamma z := by
  change τ.multiplier r * τ.gamma z = _
  rw [multiplier, dite_eq_left hr]

omit [Finite k] in
theorem onGrade_injective (r : ℚ) : Function.Injective (τ.onGrade r) := by
  have h : τ.multiplier r ≠ 0 := by
    unfold multiplier
    split
    · exact zpow_ne_zero _ (Units.ne_zero _)
    · exact one_ne_zero
  intro z w he
  exact τ.gamma.injective (mul_left_cancel₀ h he)

/-- Coordinate description of a field automorphism. Both the action on
unramified integers and the ratios on the chosen roots are tested by
the residue map of the maximal unramified extension. -/
def Realizes (B : TameFrame A) (σ : Gal(B.tameField/F)) : Prop :=
  (∀ x : fixedFieldIntegers F, ∃ y : fixedFieldIntegers F,
    σ (B.fromUnramified x.val) = B.fromUnramified y.val ∧
    B.residue (residue _ y) = τ.gamma (B.residue (residue _ x))) ∧
  ∀ e : TameIndex (ringChar k), ∃ u : fixedFieldIntegers F,
    σ (B.rootElement e) = B.fromUnramified u.val * B.rootElement e ∧
    B.residue (residue _ u) = τ.zeta.component e

end TameOperator

/-- Normality and the two directions of the correspondence between tame
coordinates and automorphisms of the generated extension. -/
def TameOperatorStatement : Prop :=
  ∀ {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} (B : TameFrame A),
    Normal F B.tameField ∧
    (∀ τ : TameOperator k, ∃! σ : Gal(B.tameField/F), τ.Realizes B σ) ∧
    ∀ σ : Gal(B.tameField/F), ∃! τ : TameOperator k, τ.Realizes B σ

end Langlands.Endoscopy.Weighted
