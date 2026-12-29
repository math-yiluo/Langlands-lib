import Langlands.Endoscopy.Global.EllipticData
import Langlands.GroupScheme.ZExtension
import Langlands.Global.FiniteCompletionIntegers

/-! # A global K-group through a quasi-split component -/

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

/-- Existence through a prescribed quasi-split group with simply connected derived group,
with given closure maps and hyperspecial levels at every unramified finite place. -/
def GlobalKGroupExistenceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive U → IsQuasiSplit U → HasSimplyConnectedDerivedGroup U →
    ∀ c : ∀ v : Place F, ClosureMap F (AtPlace F v),
      ∃ (H : GlobalKGroup F) (i : H.Index),
        (H.component i).G = U ∧
        (∀ j, IsIso (H.component j).π) ∧
        (∀ v, (H.localization v).closure = c v) ∧
        ∀ v : FinitePlace F,
          IsUnramifiedGroup v ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).obj U) →
          let j := (H.localization (.inr v)).index i
          let G := ((H.localGroup (.inr v)).component j).G
          IsUnramifiedGroup v G ∧
            (letI := FiniteCompletion.valuativeRel v
             ∃ M : IntegralModel 𝒪[FiniteCompletion F v] (FiniteCompletion F v) G,
               IsReductive M.group ∧ M.integralPoints = H.integral v j)

end Langlands.Endoscopy.Global
