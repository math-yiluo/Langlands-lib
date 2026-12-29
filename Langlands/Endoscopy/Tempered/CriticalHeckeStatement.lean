import Langlands.Stabilization.StandardModel.FamilyHecke
import Langlands.Stabilization.StandardModel.FamilyCofinal

/-! # Hecke lemmas for the critical families -/

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel

universe B V₁ Z T Q y d₁ a₁ b₂ c₁ y₁ n₁ g₁

/-- The supplementary and cofinal comparison lemmas at the levels of the
ordinary and companion applications to the critical parameter. -/
def CriticalHeckeStatement : Prop :=
    FamilyHeckeLemmas.{B,0,0,0,V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁} ∧
    FamilyCofinalLemmas.{B,0,0,0,V₁,d₁,a₁,b₂,c₁,y₁,n₁}

end Langlands.Endoscopy.Tempered
