import Langlands.Representation.CuspidalInduction.SmallerFlat
/-! Closing the first-cell argument from geometric line data and
old transport. Only the backward endpoint is translated. -/
noncomputable section
namespace CuspidalInduction.CutStep
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v a d
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} {A : CutStep π T X I b}
    {x y z : T} {i : A.incident x} {j : A.incident z}

structure ThroughLine (A : CutStep π T X I b) (s : ℝ≥0) {x z : T} (y : T)
    (i : A.incident x) (j : A.incident z) where
  U : Subgroup G
  Q : Subgroup G
  Q' : Subgroup G
  m : G
  fixes : m • x = x
  mem : m ∈ Q
  k : A.incident x
  left : A.SmallerFlat s k U Q
  right : A.SmallerFlat s j U Q'
  near : y ∈ left.Z
  grow : U ⊓ A.K x s ≤ U ⊓ A.K z s
  grow' : U ⊓ A.K y s ≤ U ⊓ A.K z s
  shrink : Q ⊓ A.K z s ≤ Q ⊓ A.K x s
  shrink' : Q ⊓ A.K y s ≤ Q ⊓ A.K x s
  norm : ∀ l ∈ left.J, ∀ r, r ∈ Q ↔ l*r*l⁻¹ ∈ Q
  move : (A.pair x s i.val).Moves (A.pair x s k.val) m⁻¹
  cell : ∀ v, π m⁻¹ (A.R (A.top i.val) v) = A.R (A.top k.val) (π m⁻¹ v)
  endpoint : z ∈ left.Z

namespace ThroughLine
variable (D : A.ThroughLine s y i j)

local instance compactK (A : CutStep π T X I b) (x : T) (s : ℝ≥0) : CompactSpace (A.K x s) :=
  isCompact_iff_compactSpace.mp (A.compact x s)

theorem atX : ∀ g ∈ A.K x s, ∃ u ∈ A.K z s, ∃ l ∈ A.K x s,
    (∀ a, a ∈ D.Q ⊓ A.K x s ↔ l*a*l⁻¹ ∈ D.Q ⊓ A.K x s) ∧
      ∃ q ∈ D.Q ⊓ A.K x s, u*l*q = g := by
  intro g hg
  let F := D.left.F x D.left.point
  obtain ⟨⟨u,l,q⟩,eq⟩ := F.product.2.2.2 ⟨g,hg⟩
  have hu : u.val.val ∈ D.U ⊓ A.K x s := F.pos ▸
    (show u.val.val ∈ F.D.U.map (A.K x s).subtype from
      Subgroup.mem_map_of_mem _ u.property)
  have hq : q.val.val ∈ D.Q ⊓ A.K x s := F.neg ▸
    (show q.val.val ∈ F.D.V.map (A.K x s).subtype from
      Subgroup.mem_map_of_mem _ q.property)
  have hl := F.sub l.property
  refine ⟨u.val.val,(D.grow hu).2,l.val,hl,?_,q.val.val,hq,congrArg Subtype.val eq⟩
  intro a
  refine and_congr (D.norm _ l.property a) ?_
  change a ∈ A.K x s ↔ l.val*a*l.val⁻¹ ∈ A.K x s
  constructor
  · exact fun ha => (A.K x s).mul_mem ((A.K x s).mul_mem hl ha) ((A.K x s).inv_mem hl)
  intro h
  simpa [mul_assoc] using (A.K x s).mul_mem
    ((A.K x s).mul_mem ((A.K x s).inv_mem hl) h) hl

theorem atZ : ∀ g ∈ A.K z s, ∃ u ∈ D.U ⊓ A.K z s, ∃ l,
    (∀ a, a ∈ D.U ⊓ A.K z s ↔ l*a*l⁻¹ ∈ D.U ⊓ A.K z s) ∧
      ∃ q ∈ D.Q ⊓ A.K z s, u*l*q = g := by
  intro g hg
  let F := D.left.F z D.endpoint
  obtain ⟨⟨u,l,q⟩,eq⟩ := F.product.2.2.2 ⟨g,hg⟩
  have hu : u.val.val ∈ D.U ⊓ A.K z s := F.pos ▸
    (show u.val.val ∈ F.D.U.map (A.K z s).subtype from
      Subgroup.mem_map_of_mem _ u.property)
  have hq : q.val.val ∈ D.Q ⊓ A.K z s := F.neg ▸
    (show q.val.val ∈ F.D.V.map (A.K z s).subtype from
      Subgroup.mem_map_of_mem _ q.property)
  refine ⟨u.val.val,hu,l.val,?_,q.val.val,hq,congrArg Subtype.val eq⟩
  rw [← F.pos]
  have h : l.val ∈ Subgroup.normalizer (F.D.U.map (A.K z s).subtype : Set G) :=
    Subgroup.le_normalizer_map (A.K z s).subtype
      ⟨Subgroup.inclusion F.sub l,F.D.normU l,rfl⟩
  exact Subgroup.mem_normalizer_iff.mp h

variable [T2Space G] [TotallyDisconnectedSpace G]

def groups : LineGroups π (A.K x s) (A.K z s) where
  Qx := (OrbitGroup.ofCompact A.smooth (A.K x s) (A.compact _ _) (A.units _ _)).part
    (D.Q ⊓ A.K x s) inf_le_right
  Qz := D.Q ⊓ A.K z s
  U := (OrbitGroup.ofCompact A.smooth (A.K y s) (A.compact _ _) (A.units _ _)).part
    (D.U ⊓ A.K y s) inf_le_right
  Uz := (OrbitGroup.ofCompact A.smooth (A.K z s) (A.compact _ _) (A.units _ _)).part
    (D.U ⊓ A.K z s) inf_le_right
  grow := D.grow'
  shrink := D.shrink
  fwd := inf_le_right
  back := inf_le_right
  atX := D.atX
  atZ := D.atZ


theorem first (hs : s < b) (choice : D.left.OldTransport)
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (simple : IsAtom M)
    (old : M.toSubmodule ≤ (A.R (A.top i.val)).range)
    (pure : M.toSubmodule ≤ (A.pair x s i.val).space) :
    (∃ w ∈ M, w ∈ fixedVectors π D.groups.Qx.H ∧ w ≠ 0) ∧
      ∀ v ∈ M, v ∈ fixedVectors π D.groups.Qx.H → D.groups.U.avg v ∈ A.value y s := by
  obtain ⟨M₀,si,tr,ol,pu⟩ := (A.layer x hs).pull_atom (m := D.m) (i := i) (j := D.k)
    D.move D.cell M simple old pure
  obtain ⟨N,sn,h,all⟩ := D.left.spread M₀ si ol pu hs choice
  have norm := A.conjugate D.m x s
  rw [D.fixes] at norm
  let _ := D.left.compJ
  exact (D.left.F x D.left.point).first_average (A.units x s) (A.units y s) (D.left.F y D.near) A.smooth N sn
    M₀ si h D.mem norm D.norm D.shrink' tr _ (all y D.near) D.groups.U rfl

end ThroughLine
end CuspidalInduction.CutStep
