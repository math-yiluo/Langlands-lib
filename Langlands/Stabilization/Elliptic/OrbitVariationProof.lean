import Langlands.Stabilization.Elliptic.OrbitVariation
import Langlands.Stabilization.Elliptic.OrbitVariationForward
import Langlands.Stabilization.Elliptic.OrbitVariationConverse
import Langlands.Stabilization.Elliptic.CocenterApproximationReduction
import Langlands.Global.AdelicCocenterFactorizationProof

/-! # The orbit criterion for the variation of the first obstruction -/

namespace Langlands.Stabilization.Elliptic

set_option autoImplicit false

/-- The orbit criterion of Kottwitz (1986), proof of Theorem 6.6, from the cocenter
approximation. -/
theorem orbitVariation_of_cocenterApproximation (hAC : CocenterApproximationStatement) :
    OrbitVariationStatement := by
  intro F _ _ G r hr γA _ y hy y'
  constructor
  · rintro ⟨k, hk⟩
    exact r.isTorusVariation_of_hasFirstClass hr hy hk
  · intro hv
    exact OrbitVariationConverse.hasFirstClass_conj_of_isTorusVariation hAC r hr
      (fun _ _ hσ x => r.conjugate_adelicIso hr.2.1 hσ x) γA y hy y' hv

/-- The orbit criterion of Kottwitz (1986), proof of Theorem 6.6, from the factorization
`C(𝔸) = C(F) · q(G(𝔸))` of the adelic points of the cocenter. -/
theorem orbitVariation_of_adelicCocenterFactorization
    (hACF : Global.AdelicCocenterFactorizationStatement) : OrbitVariationStatement :=
  orbitVariation_of_cocenterApproximation
    (cocenterApproximation_of_adelicCocenterFactorization hACF)

/-- The orbit criterion of Kottwitz (1986), §6.4 and proof of Theorem 6.6: if `γ` has first
class `y`, the first classes of the adelic conjugates of `γ` are exactly the classes `y'` for
which `y'/y` is a torus variation. -/
theorem orbitVariation : OrbitVariationStatement :=
  orbitVariation_of_adelicCocenterFactorization Global.adelicCocenterFactorization

end Langlands.Stabilization.Elliptic
