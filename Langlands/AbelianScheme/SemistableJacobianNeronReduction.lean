import Langlands.AbelianScheme.NeronModelExistenceStatement
import Langlands.AbelianScheme.SemiabelianModelNeronStatement
import Langlands.AbelianScheme.SemistableJacobianNeronStatement
import Langlands.AbelianScheme.SemistableJacobianSemiabelianModelStatement

/-! # Semiabelian Néron reduction of Jacobians from a semiabelian group model -/

noncomputable section

universe u

namespace Langlands.AbelianScheme

/-- The existence of Néron models of abelian varieties, the passage of semiabelian reduction
from a group model to the Néron model, and the semiabelian group model of the Jacobian of a
curve with a normal semistable model give the semiabelian Néron reduction of that Jacobian
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §7.4, discussion of Theorem 1). -/
def SemistableJacobianNeronReductionStatement : Prop :=
  NeronModelExistenceStatement.{u} → SemiabelianModelNeronStatement.{u} →
    SemistableJacobianSemiabelianModelStatement.{u} → SemistableJacobianNeronStatement.{u}

/-- The Néron model of the Jacobian receives semiabelian reduction from the semiabelian group
model. -/
theorem semistableJacobianNeronReduction : SemistableJacobianNeronReductionStatement.{u} := by
  intro hN hM hG V K _ _ _ _ _ _ X x C c i J F hx hX hi hc hJ
  obtain ⟨G, hs, hsep, hqc, he, hred⟩ := hG V K X x C c i J F hx hX hi hc hJ
  obtain ⟨N⟩ := hN V K J
  exact ⟨N, hM V K J N G hs hsep hqc he hred⟩

end Langlands.AbelianScheme
