import Langlands.Covering.KazhdanPatterson.KPArchLinearPowers
import Langlands.Global.ArchimedeanConvolution

/-! # Pullbacks over the regular locus at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands Filter
open scoped _root_.Topology

/-- Regularity at every infinite place gives compact support in the ordinary
variable of a power pullback, and only local smoothness on this compact
set is needed for the ordinary test space. -/
def KPArchRegularPowerStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r n : ℕ), n ≠ 0 →
    ∀ C : Set (InfiniteAdelicGL K r), IsCompact C →
    (∀ z ∈ C, ∀ v, IsRegularSemisimple (infiniteCoordinates K r z v)) →
    IsCompact {x : InfiniteAdelicGL K r | x ^ n ∈ C} ∧
      ∀ f : InfiniteAdelicGL K r → ℂ, (∀ x, x ^ n ∉ C → f x = 0) →
      (∀ x, x ^ n ∈ C → ∃ g : SmoothFunctions K r, f =ᶠ[𝓝 x] g.val) →
      ∃ g : SmoothCompactKernel K r, g.val.val = f

end Langlands.KazhdanPatterson
