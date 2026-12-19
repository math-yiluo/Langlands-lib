import Langlands.LocalFactor.Inductive.SystemStatement

/-! # The degree correction for induction of local constants -/

namespace Langlands.LocalFactor.Inductive

universe uF uV

open CommonClosure NonabelianSystem VirtualRepresentation

/-- The ratio of the induced and original constants factors through virtual degree,
with its value on the trivial line as the correction factor. -/
theorem systemInductionCorrection {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) :
    SystemInductionCorrectionStatement.{uF, uV} F := by
  intro e ε hε E L h ψ μ μL x ψL one lam
  let ratio : Virtual.{uF, uV} F L →+ Additive ℂˣ :=
    (valueAddHom F ε hε.2.1 E ψ μ).comp (induce F E L h).toAddMonoidHom -
      valueAddHom F ε hε.2.1 L ψL μL
  have hone : degree F L one = 1 := ExactGrothendieckGroup.degree_characterClass _
  have hz : x - degree F L x • one ∈ DegreeZero F L := by
    change degree F L (x - degree F L x • one) = 0
    rw [map_sub, map_smul, hone, smul_eq_mul, mul_one, sub_self]
  have hr : ratio (x - degree F L x • one) = 0 := by
    apply sub_eq_zero.mpr
    exact congrArg Additive.ofMul (hε.2.2.2.1 E L h ψ μ μL ⟨_, hz⟩)
  rw [map_sub, map_zsmul, sub_eq_zero] at hr
  exact congrArg Additive.toMul (sub_eq_iff_eq_add.mp hr)

end Langlands.LocalFactor.Inductive
