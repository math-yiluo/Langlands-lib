import Langlands.Representation.RealReductive.UnitaryCoinvariantBoundStatement
import Langlands.Representation.RealReductive.UnitaryCoinvariantPrincipal
import Langlands.Representation.RealReductive.UnitaryCoinvariantLimit
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.ChamberExpansionExponentComparison

/-! # The unnormalized bound on the ordinary nilradical quotient -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive

open UnitaryCoinvariants
open private mem_closure_openPositiveChamber from
  Langlands.Representation.RealReductive.ChamberExpansionExponentComparison

universe u v w

set_option maxHeartbeats 800000 in
/-- The transpose weights on the ordinary nilradical quotient of an irreducible
admissible unitarizable module are nonnegative in real part on the closed chamber. -/
theorem unitaryCoinvariantBound : UnitaryCoinvariantBoundStatement.{u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ X hi ha hu P hP H hH f hf hn c hc
  have hR := R.isInnerType_of_connectedSpace
  obtain ⟨σ, ν, hirr, hunit, hfin, he, T, hT, hne⟩ :=
    principal_at_weight X hP hR hi ha H c f hf hn hc
  obtain ⟨a, hne', hb⟩ := bounded_dual X hR hi ha hu σ ν hirr hunit T hT hne
  let η := P.hermitianDualExponent ν
  have hopen : P.openPositiveChamber ⊆ {Y : P.splitPart | (η Y).re ≤ P.rho Y} :=
    fun Y hY => bound_open σ η hR hP hirr hunit a hne' hb Y hY
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have hcont : Continuous fun Y : P.splitPart => (η Y).re :=
    Complex.continuous_re.comp (LinearMap.continuous_of_finiteDimensional
      (show P.splitPart →ₗ[ℝ] ℂ from η))
  have hle : (P.hermitianDualExponent ν H).re ≤ P.rho H :=
    closure_minimal hopen (isClosed_le hcont P.rho.continuous_of_finiteDimensional)
      (mem_closure_openPositiveChamber hH)
  rw [P.hermitianDualExponent_apply, Complex.neg_re, Complex.conj_re] at hle
  rw [← he, Complex.add_re, Complex.ofReal_re]
  exact neg_le_iff_add_nonneg'.mp hle

end Langlands.RealReductive
