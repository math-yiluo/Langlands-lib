import Langlands.Endoscopy.Classification.LocalSystem

/-! # Detecting unitarity from the character on identity-component tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis

universe u v w i g r o

namespace LocalGroup
variable (H : LocalGroup.{g})

/-- Full Schwartz–Bruhat tests supported on the specified open subgroup. -/
abbrev IdentityTest := {f : SchwartzBruhat H.X // ∀ x, x ∉ H.identity → f x = 0}

/-- Restrictions of finite complex linear combinations of irreducible
admissible unitarizable characters. All representations act on the full group. -/
def UnitarySpan : Submodule ℂ (H.IdentityTest → ℂ) :=
  Submodule.span ℂ {d | ∃ (V : SmoothRep.{0,g,r} ℂ H.X) (h : V.IsAdmissible),
    V.IsIrreducible ∧ IsUnitarizable V.representation ∧
    d = fun f => Character.distribution H.haar V.representation h f.val}

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The normalized distribution at the distinguished representative, on
identity-component tests. The Arthur shift is built into `distribution`. -/
def arthurTrace (x : Key K) (f : (B.group x).IdentityTest) : ℂ :=
  B.S.distribution (B.P x) (B.packet x) (B.P x).sArthur f.val

end PacketTable

/-- The forward implication in the second part is the local passage from
the restricted trace comparison to forms on the original occurrences. -/
def IdentityUnitaryStatement : Prop :=
  (∀ (H : LocalGroup.{g}),
    (H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2) →
    ∀ (J : Type o) [Fintype J] (label : J → LocalGroup.Irr.{g,r} H),
      (fun f : H.IdentityTest => ∑ j, H.theta (label j) f.val) ∈ H.UnitarySpan.{g,r} →
      ∀ j, H.Unitary (label j)) ∧
  ∀ (W : Type u) [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K), 0 < x.G.degree →
      (B.arthurTrace x ∈ (B.group x).UnitarySpan.{g,r} ↔ B.UnitaryMembers x)

end Langlands.Endoscopy.Classification
