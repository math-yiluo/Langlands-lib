import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocks
import Langlands.Endoscopy.Classical.TitsCentralLatticeProof

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Aubert.General
open scoped Classical

universe u l g d

namespace CentralBlocks

variable {k : Kind} {n : ℕ} {L : Levi k n}

private theorem zero_block {i : Fin n} (hi : coord L i = 0) : block L i = 0 := by
  ext j
  simp [block, hi]

private theorem pivot {i : Fin n} (hi : coord L i ≠ 0) : block L i i = 1 := by
  have hn : coord L i ≠ -coord L i := by
    intro h
    apply hi
    ext y
    have he := congrFun h y
    simp only [Pi.neg_apply] at he
    simp only [Pi.zero_apply]
    omega
  simp [block, hn]

private theorem same (i : Fin n) {j l : Fin n} (h : ∀ y : L.splitCenter, y.val j = y.val l) :
    block L i j = block L i l := by
  have he : coord L j = coord L l := funext h
  simp only [block, he]

private theorem opposite (i : Fin n) {j l : Fin n}
    (h : ∀ y : L.splitCenter, y.val j = -y.val l) :
    block L i j = -block L i l := by
  have he : coord L j = -coord L l := funext h
  simp only [block, he, neg_eq_iff_eq_neg, neg_neg, neg_sub]

/-- The diagram equations and all four shapes of Levi equations are preserved
by the signed block construction. -/
theorem block_mem (L : Levi k n) (i : Fin n) : block L i ∈ L.splitCenter := by
  constructor
  · ext j
    have he (y : L.splitCenter) := congrFun y.property.1 j
    simp only [Signed.act, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at he ⊢
    split <;> rename_i h
    · exact (opposite i (fun y => by simpa [h] using (he y).symm)).symm
    · exact same i (fun y => by simpa [h] using he y)
  · intro r hr
    have he (y : L.splitCenter) := y.property.2 r hr
    rcases Coroot.positive_iff.mp (Finset.mem_filter.mp hr).1 with
      ⟨j,l,_,rfl⟩ | ⟨_,j,l,_,rfl⟩ | ⟨_,j,rfl⟩ | ⟨_,j,rfl⟩ <;>
      simp only [axis, sub_dotProduct, add_dotProduct, single_dotProduct, one_mul] at he ⊢
    · exact sub_eq_zero.mpr (same i (fun y => sub_eq_zero.mp (he y)))
    · exact eq_neg_iff_add_eq_zero.mp (opposite i (fun y => eq_neg_iff_add_eq_zero.mpr (he y)))
    · exact eq_neg_iff_add_eq_zero.mp (opposite i (fun y => eq_neg_iff_add_eq_zero.mpr (he y)))
    · have hz := opposite (L := L) i (j := j) (l := j) (fun y => by rw [he, neg_zero])
      omega

private def support (x : Lattice n) := Finset.univ.filter fun j => x j ≠ 0

private theorem mem_support {x : Lattice n} {i : Fin n} : i ∈ support x ↔ x i ≠ 0 := by
  simp [support]

/-- Integral generation by eliminating a nonzero coordinate together with
its signed block. -/
theorem generate (L : Levi k n) (H : AddSubgroup (Lattice n))
    (hb : ∀ i, block L i ∈ H) : L.splitCenter ≤ H := by
  intro x hx
  induction x using WellFounded.induction (measure fun z => (support z).card).wf with
  | h x ih =>
    by_cases hz : x = 0
    · exact hz ▸ H.zero_mem
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! he
      exact hz (funext he)
    have hn : coord L i ≠ 0 := fun hc => hi (congrFun hc ⟨x,hx⟩)
    let z := x - x i • block L i
    have hz' : z ∈ L.splitCenter := L.splitCenter.sub_mem hx
      (L.splitCenter.zsmul_mem (block_mem L i) (x i))
    have hlt : support z ⊂ support x := by
      constructor
      · intro j hj
        rw [mem_support] at hj ⊢
        intro hj0
        have ha : coord L j ≠ coord L i := fun e => hi ((congrFun e ⟨x,hx⟩).symm.trans hj0)
        have hb' : coord L j ≠ -coord L i := by
          intro e
          have hji : x j = -x i := congrFun e ⟨x,hx⟩
          omega
        exact hj (by simp [z, hj0, block, ha, hb'])
      · intro hsub
        have hh := mem_support.mp (hsub (mem_support.mpr hi))
        exact hh (by simp [z, pivot hn])
    have hm : z ∈ H := ih z (Finset.card_lt_card hlt) hz'
    simpa [z] using H.add_mem hm (H.zsmul_mem (hb i) (x i))

variable {K : Type l} [Field K] {G : Type g} [Group G] [TopologicalSpace G]
  {U : Frame k n K G} {D : Parabolic G}

/-- Cocharacter addition is multiplication at every field unit, even though
`Frame.eval` chooses a representative separately for each cocharacter. -/
theorem eval_add {B : Type u} [Field B] [Algebra B K] (h : U.Realizes L D B)
    (y z : L.splitCenter) (t : Bˣ) :
    Frame.eval h (y + z) t = Frame.eval h y t * Frame.eval h z t := by
  apply Subtype.ext
  apply h.1.1
  rw [Subgroup.coe_mul, h.1.2.2, (Frame.represents_eval h (y + z)).1,
    (Frame.represents_eval h y).1, (Frame.represents_eval h z).1]
  unfold torus
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  have he : exponent k (y + z).val j = exponent k y.val j + exponent k z.val j := by
    simp only [exponent, AddSubgroup.coe_add, Pi.add_apply]
    split
    · rfl
    · split <;> omega
  rw [he, zpow_add₀ (Units.ne_zero _)]

/-- The image need not be central in the disconnected Levi at every unit. -/
def evaluation {B : Type u} [Field B] [Algebra B K] (h : U.Realizes L D B) (t : Bˣ) :
    L.splitCenter →+ Additive D.M :=
  AddMonoidHom.mk' (fun y => Additive.ofMul (Frame.eval h y t)) (eval_add h · · t)

end CentralBlocks

open CentralBlocks

theorem classicalCentralBlocks : ClassicalCentralBlocksStatement.{u,l,g,d} := by
  intro k n L
  refine ⟨block_mem L, generate L, ?_⟩
  intro B _ K _ _ G _ _ U D h t τ V _ _ π hblock
  have h0 : Frame.eval h 0 t = 1 := map_zero (evaluation h t)
  let S : AddSubgroup L.splitCenter := {
    carrier := {y | ∀ v, π (Frame.eval h y t) v = ((τ y.val).toMul : ℂ) • v}
    zero_mem' := by
      intro v
      simp [h0]
    add_mem' := by
      intro y z hy hz v
      rw [eval_add, map_mul, Module.End.mul_apply, hz, map_smul, hy,
        AddSubgroup.coe_add, map_add, toMul_add, Units.val_mul, mul_smul, smul_comm]
    neg_mem' := by
      intro y hy v
      have he : Frame.eval h (-y) t * Frame.eval h y t = 1 := by
        rw [← eval_add, neg_add_cancel, h0]
      have hv := congrArg (fun m => π m v) he
      change π (Frame.eval h (-y) t * Frame.eval h y t) v = π 1 v at hv
      rw [map_mul, Module.End.mul_apply, hy, map_smul, map_one, Module.End.one_apply] at hv
      rw [AddSubgroup.coe_neg, map_neg, toMul_neg, Units.val_inv_eq_inv_val]
      exact (eq_inv_smul_iff₀ (Units.ne_zero _)).mpr hv }
  have hs : L.splitCenter ≤ S.map L.splitCenter.subtype := by
    apply generate
    intro i
    let y : L.splitCenter := ⟨block L i, block_mem L i⟩
    refine ⟨y, ?_, rfl⟩
    by_cases hi : coord L i = 0
    · have hy : y = 0 := Subtype.ext (zero_block hi)
      rw [hy]
      exact S.zero_mem
    obtain ⟨m,hm,hπ⟩ := hblock i hi
    have he : Frame.eval h y t = m := by
      apply Subtype.ext
      apply h.1.1
      exact ((Frame.represents_eval h y).1 t).trans hm.symm
    intro v
    rw [he]
    exact hπ v
  intro y
  obtain ⟨z,hz,he⟩ := hs y.property
  have hzy : z = y := Subtype.ext he
  exact hzy ▸ hz

end Langlands.Endoscopy.GenericIntertwining
