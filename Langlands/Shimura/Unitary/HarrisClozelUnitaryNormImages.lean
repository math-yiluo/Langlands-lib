import Langlands.Shimura.Unitary.CMData
import Langlands.Shimura.Unitary.UnitaryTwistedNorm

/-! # Rational unitary points are twisted norms in the division algebra -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.HarrisClozel

open NumberField

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  (σ : SecondKindInvolution E F A)

local notation "s" => σ.involution

/-- At an actual rational unitary point, its image in the division algebra
satisfies the twisted norm equation for at least one rational unit. -/
def IsRationalTwistedNorm (a : Aˣ) : Prop :=
  ∃ δ : Aˣ, (s).twistedNorm δ = a

omit [NumberField E] [IsScalarTower E F A] in
/-- Every rational unitary point of the division algebra is a twisted norm. -/
theorem isRationalTwistedNorm_unitary (g : (s).unitary) : IsRationalTwistedNorm σ g.val := by
  have hg : g.val * (s).units g.val = 1 :=
    Units.ext (((s).mem_unitary_iff g.val).mp g.2)
  have hσg : (s).units g.val = g.val⁻¹ := by
    calc
      (s).units g.val = g.val⁻¹ * (g.val * (s).units g.val) := by group
      _ = g.val⁻¹ := by rw [hg, mul_one]
  have h (δ : Aˣ) (hδ : δ = g.val * (s).units δ) : IsRationalTwistedNorm σ g.val := by
    refine ⟨δ, ?_⟩
    change δ * (s).units δ⁻¹ = g.val
    rw [AlgebraInvolution.units_inv]
    calc
      δ * ((s).units δ)⁻¹ = (g.val * (s).units δ) * ((s).units δ)⁻¹ :=
        congrArg (· * ((s).units δ)⁻¹) hδ
      _ = g.val := by group
  by_cases hgneg : g.val.val = -1
  · obtain ⟨x, hx⟩ : ∃ x : F, cmConjugation E F x ≠ x := by
      by_contra! h
      exact cmConjugation_ne_one E F (AlgEquiv.ext h)
    let b := algebraMap F A (x - cmConjugation E F x)
    have hb : b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F A) (algebraMap F A).injective).mpr (sub_ne_zero.mpr hx.symm)
    let δ := Units.mk0 b hb
    have hσb : s b = -b := by
      change s (algebraMap F A (x - cmConjugation E F x)) =
        -(algebraMap F A (x - cmConjugation E F x))
      rw [σ.onCenter, map_sub, cmConjugation_involutive, ← neg_sub, map_neg]
    apply h δ
    apply Units.ext
    change b = g.val.val * s b
    rw [hgneg, hσb, neg_mul_neg, one_mul]
  · let b := 1 + g.val.val
    have hb : b ≠ 0 := by
      intro hz
      exact hgneg (eq_neg_of_add_eq_zero_right hz)
    let δ := Units.mk0 b hb
    apply h δ
    apply Units.ext
    change 1 + g.val.val = g.val.val * s (1 + g.val.val)
    rw [AlgebraInvolution.apply_add, AlgebraInvolution.apply_one, mul_add, mul_one]
    have hv := congrArg Units.val hσg
    change s g.val.val = (g.val⁻¹ : Aˣ).val at hv
    rw [hv, Units.mul_inv, add_comm]

end Langlands.Shimura.HarrisClozel
