import Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction
import Langlands.Correspondence.Laumon.FinitePushforwardRiemannHurwitzProof
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.FinitePushforwardSwanProof

/-!
# Ranks and conductors under finite pushforward of curves

This file proves `Langlands.Henniart.Laumon.FinitePushforwardConductorStatement`
(`finitePushforwardConductor`; Raynaud 1965, §1, Prop. 1(c), and §4, Lemmes 1–2; Serre,
*Local Fields*, VI §2, Prop. 4 and its corollary). It applies
`finitePushforwardConductorReduction` to the well-definedness of the local terms
(`localTermsStatement`), the Swan clause (`finitePushforwardSwan`) and the Riemann–Hurwitz clause
(`finitePushforwardRiemannHurwitz`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Ranks and conductors under finite pushforward of curves** (Raynaud 1965, §1, Prop. 1(c),
and §4, Lemmes 1–2; Serre, *Local Fields*, VI §2, Prop. 4). -/
theorem finitePushforwardConductor : FinitePushforwardConductorStatement.{u} :=
  finitePushforwardConductorReduction localTermsStatement finitePushforwardSwan
    finitePushforwardRiemannHurwitz

end Langlands.Henniart.Laumon
