import Langlands.Representation.CuspidalInduction.GermType
/-! Type propagation over an indexed family of flats. Only pointwise
group decompositions and regions of the building appear in the index. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} {K : T → Subgroup G}

structure FlatModel (K : T → Subgroup G) where
  pts : Set T
  L : Subgroup G
  U : Subgroup G
  Q : Subgroup G
  compact : CompactSpace L
  atPt : ∀ z ∈ pts, AtPoint (K z) L U Q

namespace FlatModel
variable (F B : FlatModel K)

structure Reach [MulAction G T] (x : T) where
  g : G
  U : Subgroup G
  Q : Subgroup G
  aligned : ∀ z ∈ B.pts, AtPoint (K z) B.L U Q
  compatible : ∀ z (hz : z ∈ B.pts), (B.atPt z hz).D.Compatible (aligned z hz).D
  group : GermProduct (K x) F.L F.U F.Q g
  maps : ∀ z ∈ F.pts, g • z ∈ B.pts
  levi : MovesGroup g F.L B.L
  pos : MovesGroup g F.U U
  neg : MovesGroup g F.Q Q

variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [∀ x, CompactSpace (K x)] {V : Type (max u uk)}
    [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (units : ∀ z, InvertibleProOrder κ (K z)) (smooth : IsSmooth π) (P : T → Module.End κ V)

def Spread (N : S κ F.L) : Prop :=
  ∀ z (hz : z ∈ F.pts), (F.atPt z hz).part (units _) smooth N ≤ (P z).range

def HasType (x : T) (M : Subrepresentation (π.comp (K x).subtype)) : Prop :=
  ∃ (hx : x ∈ F.pts) (N : S κ F.L), N.IsIrreducible ∧
    M.toSubmodule ≤ (F.atPt x hx).part (units _) smooth N ∧ F.Spread units smooth P N

variable [MulAction G T]
    (equiv : Equivariant π P)
    (move : ∀ g : G, ∀ z, MovesGroup g (K z) (K (g • z)))

include equiv move in
theorem exchange {x : T} (D : F.Reach B x) (hx : x ∈ F.pts)
    (M : Subrepresentation (π.comp (K x).subtype)) (simple : IsAtom M)
    (N : S κ F.L) (sn : N.IsIrreducible) (left : M.toSubmodule ≤ (F.atPt x hx).part (units _) smooth N)
    (right : B.HasType units smooth P x M) :
    F.Spread units smooth P N := by
  let _ := F.compact
  let _ := B.compact
  obtain ⟨hx',N',sn',hit,all⟩ := right
  have swap (z : T) (hz : z ∈ B.pts) :
      (B.atPt z hz).part (units _) smooth N' = (D.aligned z hz).part (units _) smooth N' :=
    Blocks.compatible (units z) ((B.atPt z hz).levi_units (units z)) _ _
      (B.atPt z hz).product N' (Factors.restricted (K z) smooth) (D.compatible z hz) (D.aligned z hz).product
  rw [swap] at hit
  have h := (F.atPt x hx).germ_levi (units x) (D.aligned x hx') smooth sn sn' simple
    left hit D.group D.levi (D.pos.inf D.group.normal) (D.neg.inf D.group.normal)
  intro z hz v hv
  have k := move D.g z
  have sub := (F.atPt z hz).transport (units z) (units (D.g • z)) (D.aligned _ (D.maps z hz)) smooth sn sn'
    k (D.pos.inf k) (D.neg.inf k) h
  have him := all _ (D.maps z hz)
  rw [swap] at him
  obtain ⟨w,hw⟩ := him (sub hv)
  change P (D.g • z) w = π D.g v at hw
  refine ⟨π D.g⁻¹ w,?_⟩
  have he := equiv D.g⁻¹ (D.g • z) w
  have cancel : π D.g⁻¹ (π D.g v) = v := by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  rwa [inv_smul_smul,hw,cancel] at he

end FlatModel
end CuspidalInduction
