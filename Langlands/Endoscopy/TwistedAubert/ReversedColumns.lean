import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Endoscopy.TwistedAubert.OrbitExchange
import Langlands.Endoscopy.TwistedGL.TwistedSubgroupsProof
import Langlands.Representation.Geometric.BruhatDescent
import Langlands.Representation.Geometric.OrbitRepresentatives

/-! # The pinned action on orbits when the column permutation reverses the list -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric Aubert.ActualCutComplex
universe u v w
variable {n r : ℕ} {B C : BlockShape n} {P : PairSizes n r}
    {σ : Equiv.Perm (Fin B.length)}

namespace ColumnOrbits
variable (L : ColumnOrbits B σ P)

/-- The pair indices count inwards from the two ends of the column list. -/
def OutsideIn : Prop := ∀ i b, (L.index (.inl (i,b))).val =
  if b then B.length - 1 - i.val else i.val

theorem OutsideIn.reverses (h : L.OutsideIn) (ht : L.t ≤ 1) : σ = Fin.revPerm := by
  have hc := Fintype.card_congr L.index
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hc
  ext j
  obtain ⟨(⟨i,b⟩|a),rfl⟩ := L.index.surjective j
  · rw [L.pair,h,Fin.revPerm_apply,Fin.val_rev,h]
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> omega
  · rw [L.fixed,Fin.revPerm_apply,Fin.val_rev]
    let j := L.index (.inr a)
    have hl : r ≤ j.val := by
      by_contra! hlt
      have he : L.index (.inl (⟨j.val,hlt⟩,false)) = j := Fin.ext (h _ false)
      exact Sum.inl_ne_inr (L.index.injective he)
    have hr : r ≤ j.rev.val := by
      by_contra! hlt
      have he : L.index (.inl (⟨j.rev.val,hlt⟩,true)) = j := by
        apply Fin.ext
        rw [h]
        simp only [↓reduceIte,Fin.val_rev]
        omega
      exact Sum.inl_ne_inr (L.index.injective he)
    rw [Fin.val_rev] at hr
    change j.val = _
    omega

include L in
theorem symmetric_of_reversal (hσ : σ = Fin.revPerm) : B.reverse = B := by
  apply BlockShape.ext_of_size (B₁ := B.reverse) (B₂ := B) rfl
  intro i
  have he := (L.size_eq i).symm
  rw [hσ] at he
  exact he

variable {s : Cuts n} {k : ℕ} (e : Fin k ≃ MinimalRepresentatives B (shape s))

theorem partner_reversal (hσ : σ = Fin.revPerm) (hs : reflect s = s) (i : Fin k) :
    weylDoubleCoset B (shape s) (e (L.partner e hs i)) =
      DoubleCoset.mk (blockWeyl (shape s)) (blockWeyl B)
        (Fin.revPerm * (e i).val * Fin.revPerm) := by
  rw [L.partner_coset e hs i]
  symm
  apply DoubleCoset.eq.mpr
  refine ⟨1,Subgroup.one_mem _,Fin.revPerm * L.coordinates⁻¹,?_,?_⟩
  · intro j
    change blockIndex B (L.coordinates⁻¹ j).rev = blockIndex B j
    rw [RowOrbits.block_rev (L.symmetric_of_reversal hσ),L.inverse_block,hσ,
      Fin.revPerm_apply,Fin.rev_rev]
  · rw [one_mul]
    ext j
    simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply,Fin.rev_rev]

end ColumnOrbits

variable {E : Type u} [Field E] {K : Type w} [Field K] [Algebra K E]
    (c : E ≃ₐ[K] E) (hc : c * c = 1)

private theorem diagonal_correction (B : BlockShape n) (w : Equiv.Perm (Fin n)) :
    glTwist c n hc (permutation n E w)⁻¹ * permutation n E (Fin.revPerm * w * Fin.revPerm) ∈
      B.parabolic E := by
  apply (B.mem_parabolic_iff E _).mpr
  intro i j a b hji
  rw [mul_permutation_entry,glTwist_entry,inv_inv,permutation_entry]
  have hn : w (B.index i a).rev ≠ ((Fin.revPerm * w * Fin.revPerm : Equiv.Perm (Fin n)) (B.index j b)).rev := by
    simp only [Equiv.Perm.mul_apply,Fin.revPerm_apply,Fin.rev_rev]
    intro h
    have e := congrArg (blockIndex B) (Fin.rev_injective (w.injective h))
    rw [blockIndex_index,blockIndex_index] at e
    exact hji.ne e.symm
  rw [ite_eq_right hn,map_zero,mul_zero]

private theorem mem_twisted_parabolic (hB : B.reverse = B) {x : GeneralLinear n E}
    (hx : x ∈ B.parabolic E) : glTwist c n hc x ∈ B.parabolic E := by
  have he := TwistedGL.glTwist_map_parabolic c hc B
  rw [hB] at he
  exact he ▸ (show glTwist c n hc x ∈ (B.parabolic E).map (glTwist c n hc).toMonoidHom
    from ⟨x,hx,rfl⟩)

/-- Reflection of an actual parabolic double coset. The signs in the pinned
matrix formula contribute a diagonal factor in the source parabolic. -/
theorem twist_orbit (hB : B.reverse = B) (hC : C.reverse = C) (w : Equiv.Perm (Fin n))
    (x : GeneralLinear n E)
    (hx : Induction.quotientMap (B.parabolic E) x ∈ cosetOrbit (B.parabolic E)
      (C.parabolic E) (permutation n E w)) :
    Induction.quotientMap (B.parabolic E) (glTwist c n hc x) ∈ cosetOrbit (B.parabolic E)
      (C.parabolic E) (permutation n E (Fin.revPerm * w * Fin.revPerm)) := by
  rw [quotientMap_mem_cosetOrbit_iff] at hx ⊢
  obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.eq.mp hx
  apply DoubleCoset.eq.mpr
  refine ⟨_,(B.parabolic E).mul_mem (mem_twisted_parabolic c hc hB ha)
    (diagonal_correction c hc B w),_,mem_twisted_parabolic c hc hC hb,?_⟩
  rw [map_mul (glTwist c n hc),map_mul (glTwist c n hc)]
  simp only [mul_assoc,mul_inv_cancel_left]

end Langlands.Endoscopy.TwistedAubert

namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric Aubert.ActualCutComplex InductionTransport
universe u v w
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {D : F.TopologicalData}
    {n r : ℕ} {s : Cuts n} {Y : GLComplex.{u,v} D n} (L : Y.Columns)
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s))
    {P : PairSizes n r} {σ : Equiv.Perm (Fin L.shape.length)}
    (pairs : ColumnOrbits L.shape σ P)
    {K : Type w} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
    (hc : c * c = 1)

/-- Evaluation in the given realization as an induction. -/
def value (x : Y.A) (g : GeneralLinear n F.Carrier) : letI := D.topology; ↥L.source :=
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  Induction.eval _ (L.shape.inducingRepresentation (D.leviHalfCharacter L.shape)
    L.source.representation) (L.equiv x) g

theorem value_action (x : Y.A) (g : GeneralLinear n F.Carrier) :
    L.value (action D Y.A g x) 1 = L.value x g := by
  let := D.topology
  unfold value
  rw [show L.equiv (action D Y.A g x) = _ from
    L.equiv.toIntertwiningMap.isIntertwining _ _ g x]
  change L.value x (1 * g) = _
  rw [one_mul]
  rfl

/-- It suffices to compare evaluation kernels at the identity. -/
theorem value_zero (hz : letI := D.topology; ∀ x, L.value (Y.T x) 1 = 0 ↔ L.value x 1 = 0) :
    letI := D.topology
    ∀ x g, L.value (Y.T x) (Y.θ g) = 0 ↔ L.value x g = 0 := by
  let := D.topology
  intro x g
  rw [← L.value_action,← Y.ht,hz,L.value_action]

set_option maxHeartbeats 1200000 in
/-- At most one fixed column leaves only ordinary reversal on the columns.
The twist then permutes the actual cells in every stable cut. -/
theorem exchange_of_reversal (hs : reflect s = s) (ho : pairs.OutsideIn) (ht : pairs.t ≤ 1)
    (hp : letI := D.topology; Y.θ.toMulEquiv = glTwist c n hc)
    (hsq : Function.Involutive Y.T)
    (hz : letI := D.topology; ∀ x, L.value (Y.T x) 1 = 0 ↔ L.value x 1 = 0) :
    SupportExchange (L.support O) (Y.stableValue hs) (pairs.partner O.index hs) := by
  let := D.topology
  have hσ := ColumnOrbits.OutsideIn.reverses pairs ho ht
  have hB := pairs.symmetric_of_reversal hσ
  have he : (Aubert.ActualCutComplex.shape s).cuts = s := BlockShape.cuts_cutEquiv_symm s
  have hC : (Aubert.ActualCutComplex.shape s).reverse = Aubert.ActualCutComplex.shape s :=
    RowOrbits.symmetric (by rw [he]; exact hs)
  apply L.exchange_of_orbits O pairs hs hsq
  refine ⟨?_,L.value_zero hz⟩
  intro i g hg
  rw [O.minimal] at hg
  have h := twist_orbit c hc hB hC (O.index i).val g hg
  rw [quotientMap_mem_cosetOrbit_iff] at h
  rw [O.minimal,quotientMap_mem_cosetOrbit_iff,show Y.θ g = glTwist c n hc g from
    DFunLike.congr_fun hp g]
  exact (inverse_permutation_doubleCoset_eq_of_weyl_eq F.Carrier _ _
    (pairs.partner_reversal O.index hσ hs i)).trans h

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
