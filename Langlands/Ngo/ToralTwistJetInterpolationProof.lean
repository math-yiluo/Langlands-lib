import Langlands.Ngo.ToralTwistJetInterpolation
import Langlands.Ngo.ToralTwistLinearizationProof
import Langlands.Ngo.Hitchin.WeightedTwistProof
import Langlands.Ngo.Hitchin.LinearJetInterpolation
import Langlands.Ngo.Hitchin.LinearFlatJetEvaluation

/-! # Jet evaluation on the twisted characteristic base

Apply the linear family theorems of `Hitchin` to the positive weights of the
Kostant coordinates after the outer twist.
-/

set_option autoImplicit false

universe u v w z

namespace Langlands.Ngo

open Hitchin

/-- Simultaneous interpolation and flat evaluation of jets of `c_D` in large degree,
as used in the proof of Ngô's Proposition 5.7.2. -/
theorem toralTwistJetInterpolation :
    ToralTwistJetInterpolationStatement.{u,v,w,z} := by
  intro k _ G _ p hg M _ I _ N _ P e X _ _ _ Γ _ ρ a ha A δ E
  have h := toralTwistLinearization.hasWeightedLinearization p e E hg ha
  have hc := h.isLinearCoefficientFamily X weightedTwist
  exact ⟨linearJetInterpolation k X _ hc, linearFlatJetEvaluation k X _ hc⟩

end Langlands.Ngo
