import Langlands.Endoscopy.Global.EllipticData
import Langlands.GroupScheme.AlgebraicFundamentalGroup

/-! # Inertia on the algebraic fundamental group at an unramified place -/

open AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

/-- Local inertia acts trivially on the global algebraic fundamental group through
restriction along any specified closure embedding at an unramified finite place. -/
def FundamentalGroupInertiaStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (v : FinitePlace F) (b : ClosureMap F (AtPlace F (.inr v))),
    IsUnramifiedGroup v ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).obj G) →
    ∀ σ ∈ inertia v, ∀ x : fundamentalGroup F G (AlgebraicClosure F) hG,
      fundamentalGroupGalois F G (AlgebraicClosure F) hG (b.res σ) x = x

end Langlands.Endoscopy.Global
