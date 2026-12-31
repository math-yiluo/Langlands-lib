import Langlands.Representation.CuspidalInduction.LeviSpace
import Langlands.Representation.CuspidalInduction.AtPoint
import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates
/-! Pass from the literal ordered product on the ambient group to
the parahoric functors. The input uses the order U, M, Q, hence the
arguments Q and U are reversed in orderedIntersectionProduct. -/
noncomputable section
namespace CuspidalInduction.OrderedFactors
open Langlands Langlands.BruhatTits.SpecialCompact
universe u
variable {G : Type u} [Group G] {K M U Q : Subgroup G}

def intersection (K U : Subgroup G) : U.subgroupOf K ≃ ↥(K ⊓ U) where
  toFun a := ⟨a.val.val,a.val.property,a.property⟩
  invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem normalizes (h : ∀ m ∈ M, MovesGroup m U U) (m : ↥(K ⊓ M)) :
    Subgroup.inclusion (show K ⊓ M ≤ K from inf_le_left) m ∈
      Subgroup.normalizer (U.subgroupOf K : Set K) :=
  Subgroup.mem_normalizer_iff.mpr fun a => h m.val m.property.2 a.val

theorem multiply (h : HasIwahoriIntersectionDecomposition K M Q U) :
    Function.Bijective (fun a : U.subgroupOf K × ↥(K ⊓ M) × Q.subgroupOf K =>
      a.1.val * Subgroup.inclusion (show K ⊓ M ≤ K from inf_le_left) a.2.1 * a.2.2.val) :=
  (show Function.Bijective (orderedIntersectionProduct K M Q U) from h).comp
    ((intersection K U).prodCongr ((Equiv.refl ↥(K ⊓ M)).prodCongr (intersection K Q))).bijective

variable [TopologicalSpace G] [T2Space G]

theorem closed (K U : Subgroup G) [CompactSpace ↥(K ⊓ U)] :
    IsClosed (U.subgroupOf K : Set K) := by
  let j : ↥(K ⊓ U) → K := Subgroup.inclusion inf_le_left
  have hc : Continuous j := continuous_subtype_val.subtype_mk _
  have eq : (U.subgroupOf K : Set K) = Set.range j := by
    ext a
    constructor
    · exact fun ha => ⟨⟨a.val,a.property,ha⟩,rfl⟩
    rintro ⟨b,rfl⟩
    exact b.property.2
  rw [eq]
  exact (isCompact_range hc).isClosed

variable [CompactSpace K]

omit [T2Space G] in
theorem compact (p : IsHomeomorph (orderedIntersectionProduct K M Q U)) :
    CompactSpace ↥(K ⊓ U) ∧ CompactSpace ↥(K ⊓ M) ∧ CompactSpace ↥(K ⊓ Q) := by
  let _ := (IsHomeomorph.homeomorph _ p).symm.compactSpace
  exact ⟨Function.Surjective.compactSpace continuous_fst (fun u => ⟨(u,(1 : ↥(K ⊓ M)),(1 : ↥(K ⊓ Q))),rfl⟩),
    Function.Surjective.compactSpace continuous_snd.fst (fun m => ⟨((1 : ↥(K ⊓ U)),m,(1 : ↥(K ⊓ Q))),rfl⟩),
    Function.Surjective.compactSpace continuous_snd.snd (fun q => ⟨((1 : ↥(K ⊓ U)),(1 : ↥(K ⊓ M)),q),rfl⟩)⟩

def atPoint (p : IsHomeomorph (orderedIntersectionProduct K M Q U))
    (hu : ∀ m ∈ M, MovesGroup m U U) (hq : ∀ m ∈ M, MovesGroup m Q Q) :
    AtPoint K (K ⊓ M) U Q where
  sub := inf_le_left
  D := ⟨U.subgroupOf K,Q.subgroupOf K,continuous_subtype_val.subtype_mk _,
    normalizes hu,normalizes hq⟩
  product := by
    obtain ⟨c,_,d⟩ := compact p
    exact ⟨closed K U,closed K Q,multiply p.bijective⟩
  pos := U.subgroupOf_map_subtype K
  neg := Q.subgroupOf_map_subtype K

end CuspidalInduction.OrderedFactors
