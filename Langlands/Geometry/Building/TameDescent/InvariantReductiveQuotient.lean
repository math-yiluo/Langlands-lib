import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.Rational.CharacteristicActions
import Langlands.GroupScheme.Rational.PseudoParabolicAmbientTransport
import Langlands.BruhatTits.IntegralModels.SpecialFibre

/-! # Automorphisms of a quotient by the unipotent radical -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.GroupScheme

open RelativeRoot

/-- In a represented quasi-compact quotient by the unipotent radical, every
group action by automorphisms induces an action on the quotient. -/
def InvariantReductiveQuotientStatement : Prop :=
  ∀ (k : Type u) [Field k] (H U Q : GroupScheme (Spec (CommRingCat.of k)))
    (i : U ⟶ H), IsUnipotentRadical i →
    ∀ (q : H ⟶ Q) [QuasiCompact q.hom.hom.left],
      IsFppfQuotient (SubgroupFunctor.range i) q →
      ∀ (Θ : Type u) [Group Θ] (θ : Θ →* Aut H),
        ∃ θQ : Θ →* Aut Q, ∀ t,
          q ≫ (θQ t).asIso.hom = (θ t).asIso.hom ≫ q

/-- The radical is characteristic, so the automorphisms descend by fpqc
homomorphism descent. Uniqueness supplies their group laws. -/
theorem invariantReductiveQuotient : InvariantReductiveQuotientStatement.{u} := by
  intro k _ H U Q i hi q _ hq Θ _ θ
  obtain ⟨a⟩ := hi.nonempty_quotientAutAction q hq θ
  exact ⟨a.action, a.comp_eq⟩

end Langlands.GroupScheme
