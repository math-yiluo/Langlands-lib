import Langlands.Representation.CuspidalInduction.SameFactors
import Langlands.Representation.CuspidalInduction.Contact
/-! A product presentation at a point of the fixed flat. Separate the
geometric data from the representation and its decomposition. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

structure AtPoint (K L U Q : Subgroup G) where
  sub : L ≤ K
  D : Parahoric.Pair (Subgroup.inclusion sub)
  product : D.IsProduct
  pos : D.U.map K.subtype = U ⊓ K
  neg : D.V.map K.subtype = Q ⊓ K

namespace AtPoint
variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {K J L H U Q : Subgroup G} [CompactSpace K] [CompactSpace J]
    [CompactSpace L] [CompactSpace H]
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J)
    (D : AtPoint K L U Q) (E : AtPoint J H U Q)
    (smooth : IsSmooth π) (X : S κ L) (Y : S κ H)

def part : Submodule κ V := Blocks.fiber smooth hK D.D X

omit [CompactSpace L] in
theorem full : Full (π.comp K.subtype) (D.part hK smooth X) :=
  Blocks.full ((ind D.D hK).obj X) (Factors.restricted K smooth)

include D hK in
theorem levi_units : InvertibleProOrder κ L :=
  OrbitGroup.units_le D.sub (isCompact_iff_compactSpace.mpr inferInstance) hK
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace L)).isClosed

theorem pure (sx : X.IsIrreducible) (P : Factors π) (hk : P.K = K)
    (hu : P.U.H = U ⊓ K) (hq : P.Q.H = Q ⊓ K) : D.part hK smooth X ≤ P.space := by
  have e : P = Factors.inSubgroup K hK smooth D.D.U D.D.V :=
    Factors.same hk (hu.trans D.pos.symm) (hq.trans D.neg.symm)
  rw [e,Factors.space_eq K hK (D.levi_units hK) D.D smooth D.product]
  exact Blocks.pure hK (D.levi_units hK) D.D D.product X sx _

theorem touch (le : J ≤ K) (h : H ≤ L)
    (sx : X.IsIrreducible) (sy : Y.IsIrreducible)
    (f : Y ⟶ Blocks.down h X) (inj : Function.Injective (hom f))
    (M : Subrepresentation (π.comp K.subtype)) (simple : IsAtom M)
    (sub : M.toSubmodule ≤ D.part hK smooth X) :
    ∃ a ∈ M, a ∈ E.part hJ smooth Y ∧ a ≠ 0 := by
  refine Blocks.touch smooth hK hJ (D.levi_units hK) (E.levi_units hJ) D.D E.D D.product E.product le h ?_ ?_ X Y sx sy f inj M simple sub
  · rw [E.pos,D.pos]; exact inf_le_inf_left _ le
  rw [E.neg,D.neg]; exact inf_le_inf_left _ le

theorem transfer (le : J ≤ K) (h : H ≤ L)
    (sx : X.IsIrreducible) (sy : Y.IsIrreducible)
    (f : Y ⟶ Blocks.down h X) (inj : Function.Injective (hom f))
    (W : Submodule κ V) (hw : Full (π.comp K.subtype) W)
    (sub : E.part hJ smooth Y ≤ W) : D.part hK smooth X ≤ W := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  apply atom_test (D.full hK smooth X).sub W
  intro M hm m
  obtain ⟨a,ha,ha',ne⟩ := D.touch hK hJ E smooth X Y le h sx sy f inj M hm m
  exact hw.contains_of_inter hm ha (sub ha') ne

end AtPoint
end CuspidalInduction
