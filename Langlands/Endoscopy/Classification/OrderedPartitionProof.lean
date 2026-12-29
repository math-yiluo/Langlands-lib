import Langlands.Endoscopy.Classification.OrderedPartition

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open PrincipalCuts SimultaneousTransfer
open scoped Classical TensorProduct
universe g b d

namespace ClassList
variable {V W : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    {T : Type d} [Fintype T] {X Z : ClassList} {Y : T → ClassList}

private def total (X : ClassList) (v : X.Index → V) := ∑ i, X.coeff i • v i

private theorem active (v : X.Index → V) (h : ∀ i, ¬ X.meets i → v i = 0) :
    X.total v = ∑ i : X.Active, X.coeff i.val • v i.val := by
  unfold total
  rw [← Fintype.sum_subtype_add_sum_subtype X.meets]
  refine (congrArg (_ + ·) (Finset.sum_eq_zero ?_)).trans (add_zero _)
  intro i _
  rw [h i.val i.property, smul_zero]

private theorem partition (c : T → ℂ) (e : (Σ t, (Y t).Active) ≃ X.Active)
    (v : X.Index → V) (w : ∀ t, (Y t).Index → V)
    (hv : ∀ i, ¬ X.meets i → v i = 0) (hw : ∀ t j, ¬ (Y t).meets j → w t j = 0)
    (h : ∀ t j, X.coeff (e ⟨t,j⟩).val = c t * (Y t).coeff j.val ∧
      v (e ⟨t,j⟩).val = w t j.val) :
    X.total v = ∑ t, c t • (Y t).total (w t) := by
  rw [active v hv, ← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [active _ (hw t), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h t j).1, (h t j).2, mul_smul]

private def joint (v : X.Index → V) (w : Z.Index → W) (i : (X.prod Z).Index) :
    V ⊗[ℂ] W := v i.1 ⊗ₜ[ℂ] w i.2

private theorem product (v : X.Index → V) (w : Z.Index → W) :
    X.total v ⊗ₜ[ℂ] Z.total w = (X.prod Z).total (joint (X := X) (Z := Z) v w) := by
  unfold total
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun i : X.Index × Z.Index =>
    (X.prod Z).coeff i • joint (X := X) (Z := Z) v w i)).symm
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← mul_smul]
  rfl

private theorem joint_zero {v : X.Index → V} {w : Z.Index → W}
    (hv : ∀ i, ¬ X.meets i → v i = 0) (hw : ∀ i, ¬ Z.meets i → w i = 0)
    (i : (X.prod Z).Index) (hi : ¬ (X.prod Z).meets i) : joint (X := X) (Z := Z) v w i = 0 := by
  unfold joint
  by_cases hx : X.meets i.1
  · rw [hw i.2 (fun hz => hi ⟨hx,hz⟩), TensorProduct.tmul_zero]
  · rw [hv i.1 hx, TensorProduct.zero_tmul]

omit [Fintype T] in
theorem Factors.scale {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {e : (Σ t, (Y t).Active) ≃ X.Active} {c : T → ℂ}
    (hf : X.Factors F Y e c) (hb : Bifactor.LeviBifactorStatement.{b,0,0})
    (t : T) (j : (Y t).Active) : X.coeff (e ⟨t,j⟩).val = c t * (Y t).coeff j.val := by
  obtain ⟨B,Δ,hΔ,hX,h⟩ := hf
  obtain ⟨b,δ,hδ,hY,hr,hp,h0⟩ := h t
  obtain ⟨i,hi⟩ := h0 ⟨j⟩
  let u := Δ (e ⟨t,i⟩) / δ i
  have hu : (u : ℂ) = c t := by
    apply mul_right_cancel₀ (δ i).ne_zero
    rw [← Units.val_mul, div_mul_cancel, hi]
  have cmp := hb b B (fun x y => e ⟨t,x⟩ = y)
    (by rintro x _ rfl; exact hr x)
    (by rintro x _ rfl y _ rfl; exact hp x y)
  have eq := cmp.2 δ Δ u⁻¹ hδ hΔ
    ⟨i,e ⟨t,i⟩,rfl,by rw [eq_inv_mul_iff_mul_eq, div_mul_cancel]⟩ j (e ⟨t,j⟩) rfl
  rw [hX, hY, ← hu, ← Units.val_mul, eq_inv_mul_iff_mul_eq.mp eq]

end ClassList

namespace Cut.Slice
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {C : Cut L H}
    (q : C.Slice) {R : L.ConjugacyRow} (A : Ambient H R) {S : C.leviGroup.ConjugacyRow}
    (U : OnLevi C S)

private def left (i : (q.group A).Index) :=
  C.column q.K q.z q.h (some (.inl (A.orbit i)))

private def right (j : (q.levi U).Index) :=
  C.column q.K q.z q.h (some (.inr (U.orbit j)))

private theorem left_zero (i : (q.group A).Index) (hi : ¬ (q.group A).meets i) :
    q.left A i = 0 := by
  unfold left column
  rw [Quot.sound (r := C.incidence q.K q.z q.h)
    (a := some (.inl (A.orbit i))) (b := none) hi, sub_self]

private theorem right_zero (j : (q.levi U).Index) (hj : ¬ (q.levi U).meets j) :
    q.right U j = 0 := by
  unfold right column
  rw [Quot.sound (r := C.incidence q.K q.z q.h)
    (a := some (.inr (U.orbit j))) (b := none) hj, sub_self]

private theorem equal {i : (q.group A).Index} {j : (q.levi U).Index}
    (hj : (q.levi U).meets j) (h : q.related A U i j) : q.left A i = q.right U j := by
  unfold left right column
  have rel : C.incidence q.K q.z q.h (some (.inl (A.orbit i))) (some (.inr (U.orbit j))) :=
    ⟨hj,h⟩
  rw [Quot.sound rel]

end Cut.Slice

private theorem partition_weights :
  Bifactor.LeviBifactorStatement.{b,0,0} →
  ∀ {T : Type d} [Fintype T] (c : T → ℂ)
    {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {C : Cut L H} (q : C.Slice)
    {R : L.ConjugacyRow} (A : Ambient H R) {S : T → C.leviGroup.ConjugacyRow}
    (U : ∀ t, OnLevi C (S t)),
  (∀ (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (e : (Σ t, (q.levi (U t)).Active) ≃ (q.group A).Active),
    (∀ t j, q.related A (U t) (e ⟨t,j⟩).val j.val) →
    (q.group A).Factors F (fun t => q.levi (U t)) e c →
    C.ambientWeights q.K q.z q.h A = ∑ t, c t • C.leviWeights q.K q.z q.h (U t)) ∧
  (∀ {M : LocalGroup.{g}} {J : OpenSubgroup M.X} {P : Cut M J} (r : P.Slice)
    {R' : M.ConjugacyRow} (B : Ambient J R') {S' : T → P.leviGroup.ConjugacyRow}
    (V : ∀ t, OnLevi P (S' t)),
    let X := (q.group A).prod (r.group B)
    let Y := fun t => (q.levi (U t)).prod (r.levi (V t))
    ∀ (e : (Σ t, (Y t).Active) ≃ X.Active),
      (∀ t j, q.related A (U t) (e ⟨t,j⟩).val.1 j.val.1 ∧
        r.related B (V t) (e ⟨t,j⟩).val.2 j.val.2 ∧ X.coeff (e ⟨t,j⟩).val = c t * (Y t).coeff j.val) →
      C.ambientWeights q.K q.z q.h A ⊗ₜ[ℂ] P.ambientWeights r.K r.z r.h B =
        ∑ t, c t • (C.leviWeights q.K q.z q.h (U t) ⊗ₜ[ℂ] P.leviWeights r.K r.z r.h (V t))) := by
  intro hb T _ c L H C q R A S U
  constructor
  · intro F _ _ _ _ e hr hf
    exact ClassList.partition (Y := fun t => q.levi (U t)) c e (q.left A)
      (fun t => q.right (U t)) (q.left_zero A) (fun t => q.right_zero (U t))
      fun t j => ⟨hf.scale hb t j, q.equal A (U t) j.property (hr t j)⟩
  · intro M J P r R' B S' V X Y e h
    change (q.group A).total (q.left A) ⊗ₜ[ℂ] (r.group B).total (r.left B) =
      ∑ t, c t • ((q.levi (U t)).total (q.right (U t)) ⊗ₜ[ℂ] (r.levi (V t)).total (r.right (V t)))
    simp only [ClassList.product]
    refine ClassList.partition (X := X) (Y := Y) c e _ _
      (ClassList.joint_zero (q.left_zero A) (r.left_zero B))
      (fun t => ClassList.joint_zero (q.right_zero (U t)) (r.right_zero (V t))) ?_
    intro t j
    obtain ⟨hp,hn,hc⟩ := h t j
    refine ⟨hc, ?_⟩
    unfold ClassList.joint
    rw [q.equal A (U t) j.property.1 hp, r.equal B (V t) j.property.2 hn]

end Langlands.Endoscopy.Classification.LocalGroup

namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open LocalGroup Filter
open scoped Classical TensorProduct
universe u v w i g r o a b

set_option maxHeartbeats 800000 in
theorem orderedPartition : OrderedPartitionStatement.{u,v,w,i,g,r,o,a,b} := by
  intro hb W _ _ K B D x s Y p F _ _ _ _ hj
  obtain ⟨A,b,d,e,χ,c,hb',hs,ht⟩ := hj
  refine ⟨A,b,d,e,χ,c,hb',?_,?_⟩
  · intro f hf
    obtain ⟨T,hK,hid,h⟩ := hs f hf
    refine ⟨T,hK,hid,?_⟩
    intro m hm
    filter_upwards [h m hm] with n hn
    refine ⟨hn.1,?_⟩
    intro δ
    obtain ⟨a,ha,hf⟩ := hn.2 δ
    let C := Y.ambient.cut p
    let q : C.Slice := ⟨T.K,b.val ^ n,m⟩
    have eq := (partition_weights hb (T := Σ z, ↥(c z n δ).support)
      (fun t => (χ t.1 : ℂ) ^ n * c t.1 n δ t.2.val) q (A.source δ)
      (fun t => A.levi t.1 t.2.val)).1 F a ha hf
    refine eq.trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold Finsupp.sum
    rw [Finset.smul_sum]
    simp only [mul_smul]
    exact Finset.sum_coe_sort (c z n δ).support (fun γ => (χ z : ℂ) ^ n •
      c z n δ γ • C.leviWeights T.K (b.val ^ n) m (A.levi z γ))
  · intro z f h
    obtain ⟨T,U,hT,hU,hv⟩ := ht z f h
    refine ⟨T,U,hT,hU,?_⟩
    intro m l hm hl
    filter_upwards [hv m l hm hl] with n hn
    refine ⟨hn.1,hn.2.1,?_⟩
    intro δ
    obtain ⟨a,ha⟩ := hn.2.2 δ
    let P := Y.pos.cut (Y.rows.target p z).1
    let N := Y.neg.cut (Y.rows.target p z).2
    let q : P.Slice := ⟨T.K,(d z).val ^ n,m⟩
    let r : N.Slice := ⟨U.K,(e z).val ^ n,l⟩
    have eq := (partition_weights hb (T := ↥(c z n δ).support) (fun t => c z n δ t.val)
      q (A.pos δ) (fun t => A.positive z t.val)).2 r (A.neg δ) (fun t => A.negative z t.val) a ha
    refine eq.trans ?_
    exact Finset.sum_coe_sort (c z n δ).support (fun γ => c z n δ γ •
      (P.leviWeights T.K ((d z).val ^ n) m (A.positive z γ) ⊗ₜ[ℂ]
        N.leviWeights U.K ((e z).val ^ n) l (A.negative z γ)))

end Langlands.Endoscopy.Classification.PacketTable.Transfers
