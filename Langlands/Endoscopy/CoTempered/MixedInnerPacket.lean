import Langlands.Endoscopy.CoTempered.MixedInnerKeys
import Langlands.Endoscopy.CoTempered.MixedTable
import Langlands.Endoscopy.Classification.ComponentSystem
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Packet and coordinate data at the split inner plane -/

noncomputable section
namespace Langlands.Endoscopy
open Langlands.Endoscopy.Classification Packet
open scoped Classical
universe t v k i g r o a w
set_option maxHeartbeats 1500000

/-- At a group with one element every linear map intertwines, so a
nonzero linear map between two irreducible models identifies them. -/
theorem Classification.LocalGroup.uniqueIrr (L : LocalGroup.{g}) (point : Subsingleton L.X) :
    Subsingleton L.Irr.{g,r} := by
  constructor
  intro π σ
  let hp : (L.model π).representation.IsIrreducible := π.val.exists_eq.choose_spec.choose
  let hs : (L.model σ).representation.IsIrreducible := σ.val.exists_eq.choose_spec.choose
  let : Nontrivial (L.model π) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X)
    (L.model π).representation.asModule
  let : Nontrivial (L.model σ) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L.X)
    (L.model σ).representation.asModule
  obtain ⟨f,hf⟩ := exists_ne (0 : L.model π →ₗ[ℂ] L.model σ)
  let u : (L.model π).representation.IntertwiningMap (L.model σ).representation :=
    { toLinearMap := f
      isIntertwining' := fun x => by rw [point.elim x 1, map_one, map_one]; rfl }
  have hu : u ≠ 0 := fun e => hf (congrArg Representation.IntertwiningMap.toLinearMap e)
  have bij := (Representation.IsIrreducible.bijective_or_eq_zero u).resolve_right hu
  exact Subtype.ext (π.val.exists_eq.choose_spec.choose_spec.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_of_equiv hp hs (u.ofBijective bij)).trans
      σ.val.exists_eq.choose_spec.choose_spec))

namespace CoTempered.MixedPlane.InnerKeys
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} {q : B.Presentation y}
    {j : Fin q.t} (D : InnerKeys q j)

/-- The base has at most one occurrence and the whole plane packet has
distinct labels. The temperedness assertion uses the component criterion. -/
structure SplitPacket : Prop where
  single : Subsingleton (B.packet D.base).Occ
  free : (B.packet D.z).MultiplicityFree
  tempered : B.ComponentTemperedMembers D.z
  paired : B.Paired D.z

private theorem atKey {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    (temp : L.ComponentTemperedInput G) (x : Key K) (le : x.G.degree ≤ G.degree)
    (hx : x.G.Tempered x.ψ) : (L.table K).Paired x ∧ ((L.table K).packet x).MultiplicityFree ∧
      (L.table K).ComponentTemperedMembers x := by
  obtain ⟨H,eq,ψ⟩ := x
  subst K
  obtain ⟨char,subset⟩ := temp H le ψ hx
  exact ⟨char.1, ((L.table H.extension).componentSubset_iff _).mp subset⟩

/-- The packet bounds follow from the component version of the tempered
input at a degree containing the smaller presentation. -/
theorem splitPacket {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {q : (L.table K).Presentation y} {j : Fin q.t} (E : InnerKeys q j)
    (temp : L.ComponentTemperedInput G) (point : (L.table K).TrivialEndpoint)
    (le : y.G.degree ≤ G.degree) (one : q.t = 1) (base : E.base.G = Index.splitEven 0)
    (hd : (L.table K).C.dim (q.gl j) = 1) : E.SplitPacket := by
  have zero : Subsingleton ((L.table K).group E.base).X :=
    point _ (((L.table K).group_eq E.base).trans base)
  have bound : E.z.G.degree ≤ G.degree := by
    apply le_trans _ le
    rw [E.degree,q.balance]
    have sum : ∀ (n : ℕ) (d : Fin n → ℕ) (_ : n = 1) (k : Fin n), (List.ofFn d).sum = d k := by
      rintro _ d rfl k
      fin_cases k
      simp
    rw [sum _ _ one j]
    exact Nat.le_add_left _ _
  obtain ⟨ht,ht'⟩ := E.tempered (L.presents K) hd
  have free := (atKey temp E.base (by rw [E.degree_zero]; exact Nat.zero_le _) ht).2.1
  obtain ⟨pair,fz,tz⟩ := atKey temp E.z bound ht'
  exact ⟨⟨fun _ _ => free (((L.table K).group E.base).uniqueIrr.{g,r} zero |>.elim _ _)⟩,fz,tz,pair⟩

/-- All good coordinates name the same block, even before deciding if the
block has good type. -/
theorem block (b : (B.P D.z).I) : (B.P D.z).block b = q.gl j := by
  have hm : (B.P D.z).block b ∈ (B.P D.z).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩))))
  simpa [D.blocks] using hm

/-- The generator value is independent of which copy of the block occurs. -/
theorem sign (π : (B.packet D.z).Occ) (b c : (B.P D.z).I) :
    B.sign D.z π (e b) = B.sign D.z π (e c) :=
  congrArg ((B.packet D.z).pairing π) ((B.P D.z).family.gen_eq ((D.block b).trans (D.block c).symm))

private theorem odd_pair {ι : Type i} [Fintype ι] (card : Fintype.card ι = 2)
    (s : A ι) (odd : ∑ b, s b = 1) : ∃ b, s = e b := by
  obtain ⟨b,c,hbc,h⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset ι).card = 2 by simpa using card)
  rw [h,Finset.sum_pair hbc] at odd
  have all (k : ι) : k = b ∨ k = c := by
    have hk := Finset.mem_univ k
    rwa [h,Finset.mem_insert,Finset.mem_singleton] at hk
  have alt : ∀ x y : ZMod 2, x + y = 1 → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by decide
  rcases alt _ _ odd with ⟨hb,hc⟩ | ⟨hb,hc⟩
  · refine ⟨b,funext fun k => ?_⟩
    rcases all k with rfl | rfl <;> simp [e,hb,hc,hbc.symm]
  · refine ⟨c,funext fun k => ?_⟩
    rcases all k with rfl | rfl <;> simp [e,hb,hc,hbc]

/-- An odd representative forces two good coordinates and selects exactly
one. The table labels may be arbitrary since the blocks already agree. -/
theorem fiber {W : Type w} (T : TableLabels B W) (pres : ∀ x, B.Presents x)
    (hd : B.C.dim (q.gl j) = 1) (s : A (B.P D.z).I) (odd : (B.P D.z).family.det s = 1) :
    Nonempty (MixedTable.Fiber T D.z) ∧ Fintype.card (B.P D.z).I = 2 ∧
    (B.P D.z).sArthur = 0 ∧ ∃ b, s = e b := by
  have ne : s ≠ 0 := fun hs => by rw [hs,map_zero] at odd; exact zero_ne_one odd
  have pos : 0 < Fintype.card (B.P D.z).I := by
    by_contra! h
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact ne (funext fun i => isEmptyElim i)
  have card := congrArg Multiset.card D.blocks
  simp only [ECR.Parameter.blocks,ECR.Catalog.expand,Multiset.card_add,Multiset.card_map,
    Multiset.card_singleton,Finset.card_val,Finset.card_univ] at card
  have hc : Fintype.card (B.P D.z).I = 2 := by omega
  have ht := (D.tempered pres hd).2
  refine ⟨⟨⟨ht,Multiset.card_eq_zero.mp (by omega),fun b c _ => (D.block b).trans (D.block c).symm⟩⟩,
    hc,?_,odd_pair hc s ?_⟩
  · have ha : B.C.arthurDim (q.gl j) = 1 := Nat.eq_one_of_mul_eq_one_left hd
    simp [ECR.Parameter.sArthur,D.block,ha]
  · change ∑ b, s b * (B.C.dim ((B.P D.z).block b) : ZMod 2) = 1 at odd
    simpa [D.block,hd] using odd

end CoTempered.MixedPlane.InnerKeys
end Langlands.Endoscopy
