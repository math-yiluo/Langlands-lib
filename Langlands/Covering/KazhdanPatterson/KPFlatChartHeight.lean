import Langlands.Covering.GenuineBorelIwasawaHeightSmooth

/-!
# Smooth parameter-dependent Borel heights on fixed finite slices
-/

open NumberField
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Borel height is smooth when its exponent and archimedean component
vary smoothly over a real normed space and its finite component is fixed. -/
def BorelIwasawaHeightFixedFiniteSmoothnessStatement : Prop :=
  ∀ (b : FiniteAdelicGL K r) (s : Set X) (ν : X → Fin r → ℂ)
    (a : X → ArchimedeanGL K r),
    ContDiffOn ℝ ∞ ν s →
    ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, ArchimedeanMatrix K r) ∞ a s →
    ContDiffOn ℝ ∞
      (fun x => borelIwasawaHeightCharacter (ν x)
        (AdelicGL.pair K r ((archimedeanGLCoordinates K r).symm (a x)) b)) s

theorem contDiffOn_borelIwasawaHeightCharacter_fixedFinite :
    BorelIwasawaHeightFixedFiniteSmoothnessStatement (K := K) (r := r) (X := X) := by
  intro b s ν a hν ha
  have hlog := ((contMDiff_log_iwasawaNorm_slice b).comp_contMDiffOn ha).contDiffOn
  unfold borelIwasawaHeightCharacter
  apply ContDiffOn.cexp
  apply ContDiffOn.sum
  intro i _
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hlog i)).mul
    (contDiffOn_pi.mp hν i)

end Langlands.KazhdanPatterson
