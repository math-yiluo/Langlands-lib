import Langlands.BaseChange.UnramifiedInductionHecke

/-!
# Existence and uniqueness of the spherical Hecke homomorphism of unramified induction

Waldspurger (1991), II 3 (printed p. 857); Henniart–Herb (1995), 7.8 (printed p. 170).
Statement only; see the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- For `rG + 1 = (rH + 1) d`, there is exactly one complex algebra homomorphism
`b : H_G → H_H` from the spherical Hecke algebra of `GL_{rG+1}(F)` to that of
`GL_{rH+1}(E)` with `IsUnramifiedInductionHeckeHom F E d rG rH b` (Waldspurger 1991, II 3). -/
def UnramifiedInductionHeckeHomStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p) (d rG rH : ℕ),
    rG + 1 = (rH + 1) * d →
    ∃! b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH,
      IsUnramifiedInductionHeckeHom F E d rG rH b

end Langlands.BaseChange
