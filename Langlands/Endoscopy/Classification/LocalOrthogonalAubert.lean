import Langlands.Endoscopy.Classification.LocalIndexTwoSupport
import Langlands.Endoscopy.Classification.LocalIndex

/-! # Aubert operators on the full orthogonal groups including dimension zero -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet LocalGroup HarmonicAnalysis
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a l

namespace LocalGroup
variable (L : LocalGroup.{g})

/-- The single degree-zero term on the trivial group. There is no outer coset. -/
def zeroAubert (_ : Subsingleton L.X) : AubertModels.{g,r} L where
  sharp := L.model
  irreducible π := π.val.exists_eq.choose_spec.choose
  admissible π := π.property
  separates π σ h := by
    apply Subtype.ext
    exact π.val.exists_eq.choose_spec.choose_spec.symm.trans
      (((SmoothRep.irreducibleIsoClass_eq_iff π.val.exists_eq.choose_spec.choose
        σ.val.exists_eq.choose_spec.choose).mpr h).trans σ.val.exists_eq.choose_spec.choose_spec)
  rank _ := 0
  inner := L.theta
  outer _ := 0

theorem zeroAubert_dual (h : Subsingleton L.X) (π : L.Irr.{g,r}) :
    (L.zeroAubert h).dual π = π :=
  Subtype.ext π.val.exists_eq.choose_spec.choose_spec

theorem zeroAubert_computes (h : Subsingleton L.X) (π : L.Irr.{g,r}) :
    (L.zeroAubert h).Computes π := by
  apply AubertModels.Computes.of_connected
  · intro x
    rw [h.elim x 1]
    exact Subgroup.one_mem _
  · intro f
    simp [zeroAubert, theta]

/-- The index-two complex with its own ordered root set. -/
structure ExtensionChart where
  Roots : Type
  [finite : Fintype Roots]
  [order : LinearOrder Roots]
  [nonarch : NonarchimedeanGroup L.identity.toSubgroup]
  data : ExtensionData L Roots
  system : ExtensionSystem.{g,r} L Roots data

namespace ExtensionChart
variable {L} (E : ExtensionChart.{g,r} L)

def models : AubertModels.{g,max g r} L := by
  letI := E.finite
  letI := E.order
  letI := E.nonarch
  exact E.system.models

theorem computes (π : L.Irr.{g,max g r}) : E.models.Computes π := by
  let := E.finite
  let := E.order
  let := E.nonarch
  exact E.system.computes π

end ExtensionChart
end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,max g (a+1) r,o} K)

/-- Input charts for the local Aubert operator. Only positive-degree full
orthogonal groups need an index-two extension. -/
structure GeometricOperators (k : Type a) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] where
  chart : ∀ G, B.C.kind G ≠ .evenO → RationalChart k
  equiv : ∀ G h, (chart G h).X ≃ₜ* (B.Y.group G).X
  endpoint : B.TrivialEndpoint
  extension : ∀ G, B.C.kind G = .evenO → 0 < (B.index G).degree →
    ExtensionChart.{g,max (a+1) r} (B.Y.group G)

namespace GeometricOperators
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {B} (T : B.GeometricOperators.{u,v,w,i,g,r,o,a} k)

private theorem zero_index {B : PacketTable.{u,v,w,i,g,r,o} K}
    {G : B.C.G} (h : B.C.kind G = .evenO)
    (hz : ¬ 0 < (B.index G).degree) : B.index G = Index.splitEven 0 := by
  rw [B.kind] at h
  generalize B.index G = H at h hz ⊢
  cases H with
  | evenO n disc v =>
    cases n with
    | zero => obtain rfl := v rfl; rfl
    | succ n => simp [Index.degree] at hz
  | _ => contradiction

def operators : B.Operators.{u,v,w,i,g,max g r,o,a} k where
  chart := T.chart
  equiv := T.equiv
  full G h := if hp : 0 < (B.index G).degree then (T.extension G h hp).models
    else (B.Y.group G).zeroAubert (T.endpoint G (zero_index h hp))

theorem positive (G : B.C.G) (h : B.C.kind G = .evenO) (hp : 0 < (B.index G).degree) :
    T.operators.full G h = (T.extension G h hp).models := by
  simp only [operators, dite_eq_left hp]

theorem zero (G : B.C.G) (hz : B.index G = Index.splitEven 0) :
    T.operators.models G = (B.Y.group G).zeroAubert (T.endpoint G hz) := by
  have h : B.C.kind G = .evenO := by rw [B.kind, hz]; rfl
  have hp : ¬ 0 < (B.index G).degree := by rw [hz]; exact Nat.lt_irrefl 0
  simp only [Operators.models, dite_eq_left h, operators, dite_eq_right hp]

theorem endpoint_duality (G : B.C.G) (hz : B.index G = Index.splitEven 0) (π : B.S.Irr G) :
    (B.duality T.operators.models).dual G π = π ∧
    (B.duality T.operators.models).sign G π = 1 := by
  simp only [duality, T.zero G hz, zeroAubert_dual]
  exact ⟨trivial, pow_zero _⟩

theorem endpoint_virtual (P : ECR.Parameter.{u,v,w,i} B.C)
    (hz : B.index P.group = Index.splitEven 0)
    (s : A P.I) (π : B.S.Irr P.group) (f : B.S.Test P.group) :
    (B.duality T.operators.models).virtual P s π f =
      if s ∈ P.family.plus then (B.Y.group P.group).theta π f else 0 := by
  have h : B.C.kind P.group = .evenO := by rw [B.kind, hz]; rfl
  by_cases hs : s ∈ P.family.plus <;>
    simp [duality, T.zero P.group hz, h, hs, zeroAubert]

theorem full_computes (G : B.C.G) (h : B.C.kind G = .evenO) (π : B.S.Irr G) :
    (T.operators.full G h).Computes π := by
  by_cases hp : 0 < (B.index G).degree
  · rw [T.positive G h hp]
    exact (T.extension G h hp).computes π
  · simp only [operators, dite_eq_right hp]
    exact zeroAubert_computes _ _ _

theorem computes (G : B.C.G) (π : B.S.Irr G) : (T.operators.models G).Computes π :=
  T.operators.computes T.full_computes G π

theorem virtual {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,max g (a+1) r,o,l} n)
    (hJ : U.J = B.duality T.operators.models) : U.Virtual :=
  T.operators.virtual U hJ T.full_computes

end GeometricOperators
end PacketTable
end Langlands.Endoscopy.Classification
