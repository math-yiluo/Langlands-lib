import Langlands.Endoscopy.EllipticSL2.Kappa
import Langlands.Endoscopy.EllipticSL2.RealTateIntegral

/-! # The relative sign at the nonidentity dual point for both local pairings -/

noncomputable section

namespace Langlands.Endoscopy.EllipticSL2

/-- The nonarchimedean torus pairing and the real cocharacter pairing at `s = −1`
both read the relative matrix class sign on every regular matching pair. -/
theorem kappaStatement : KappaStatement :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ τ => readsClassSign_tate τ,
    fun _ _ τ => readsClassSign_realTate τ⟩

end Langlands.Endoscopy.EllipticSL2
