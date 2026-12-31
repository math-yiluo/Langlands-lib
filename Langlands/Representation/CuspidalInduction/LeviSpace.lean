import Langlands.Representation.CuspidalInduction.Movement
import Langlands.Representation.CuspidalInduction.CommonBlock
/-! Comparing two flats in a single ambient representation. The part
for the Levi subgroup is defined on the entire space and does not depend
on the point along the flat. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u v
variable {G : Type u} [Group G] {K J L H U Q U' Q' : Subgroup G}
    {W : Type v} [AddCommGroup W] [Module κ W] {ρ : Representation κ G W}

namespace MovesGroup
variable {g : G}

theorem inverse_full (h : MovesGroup g K J) {Y : Submodule κ W}
    (p : Full (ρ.comp J.subtype) Y) : Full (ρ.comp K.subtype) (Y.comap (ρ g)) :=
  (conjugate_action g h).full_inverse p

end MovesGroup

variable [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}

def leviSpace (smooth : IsSmooth π) (L : Subgroup G) (N : S κ L) : Submodule κ V :=
  Blocks.block N (Factors.restricted L smooth)

namespace AtPoint
variable (D : AtPoint K L U Q) (smooth : IsSmooth π) (N : S κ L)

omit [IsTopologicalGroup G] in
theorem levi_eq : leviSpace smooth L N = Blocks.levi smooth D.D N := rfl

variable [CompactSpace K] [CompactSpace L] [T2Space G] [TotallyDisconnectedSpace G]

variable (hK : InvertibleProOrder κ K)

theorem neg_levi (sn : N.IsIrreducible) {w : V} (hw : w ∈ D.part hK smooth N)
    (hq : w ∈ fixedVectors π (Q ⊓ K)) : w ∈ leviSpace smooth L N := by
  rw [D.levi_eq]
  apply Blocks.backward smooth hK (D.levi_units hK) D.D N sn D.product hw
  rwa [D.neg]

theorem lift_levi (sn : N.IsIrreducible) {w : V} (hw : w ∈ leviSpace smooth L N)
    (hq : w ∈ fixedVectors π (Q ⊓ K)) (A : OrbitGroup π) (eq : A.H = U ⊓ K) :
    A.avg w ∈ D.part hK smooth N := by
  rw [OrbitGroup.same (B := Factors.radical K hK smooth D.D.U) (eq.trans D.pos.symm)]
  rw [D.levi_eq] at hw
  exact Blocks.forward smooth hK (D.levi_units hK) D.D N sn D.product hw (by rwa [D.neg])

end AtPoint
end CuspidalInduction
