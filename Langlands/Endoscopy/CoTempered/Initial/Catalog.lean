import Langlands.Endoscopy.CoTempered.Initial.BlockLabels
import Langlands.Endoscopy.CoTempered.JacquetTraceRows

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open scoped Classical

universe u g r i o w t v k a l h
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K}

namespace SwapTraceCatalog

private def coeff {α : Type*} (s : Multiset α) : α →₀ ℂ :=
  (s.map fun x => Finsupp.single x (1 : ℂ)).sum

private theorem eval_coeff {α δ : Type*} (f : α → δ → ℂ) (s : Multiset α) (z : δ) :
    Finsupp.linearCombination ℂ f (coeff s) z = (s.map fun x => f x z).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff]
  | cons x s ih =>
    simp only [coeff, Multiset.map_cons, Multiset.sum_cons, map_add,
      Finsupp.linearCombination_single, one_smul, Pi.add_apply] at ih ⊢
    rw [ih]

private theorem coeff_apply {α : Type*} (s : Multiset α) (x : α) :
    coeff s x = (s.count x : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff]
  | cons y s ih =>
    simp only [coeff, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply,
      Multiset.count_cons, Finsupp.single_apply, Nat.cast_add] at ih ⊢
    rw [ih, add_comm]
    by_cases h : x = y <;> simp [h, Ne.symm]

private theorem blocks_eq {α δ : Type*} {f : α → δ → ℂ} (h : LinearIndependent ℂ f)
    (s t : Multiset α) (he : ∀ z, (s.map fun x => f x z).sum = (t.map fun x => f x z).sum) :
    s = t := by
  have hc : coeff s = coeff t := h (by funext z; rw [eval_coeff, eval_coeff, he])
  apply Multiset.ext.mpr
  intro x
  have hh := congrArg (fun q : α →₀ ℂ => q x) hc
  simp only [coeff_apply] at hh
  exact_mod_cast hh

private theorem match_indices {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ β, ∀ j, g (e j) = f j := by
  have hc (c : γ) : Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    have hh := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at hh
    simpa [Fintype.card_subtype, Finset.card_def, eq_comm] using hh
  let e := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem trace_eq {n : ℕ} {a b g : ComplexGL n} (h : g * a = b * g) :
    Matrix.trace a.val = Matrix.trace b.val := by
  calc
    _ = Matrix.trace (g⁻¹ * (b * g)).val := by rw [← h, inv_mul_cancel_left]
    _ = Matrix.trace ((b * g) * g⁻¹).val := Matrix.trace_mul_comm _ _
    _ = _ := by rw [mul_inv_cancel_right]

variable {d : B.Swap x}

theorem comparison (E : SwapTraceCatalog d)
    (hp : B.Presents x) (ho : B.Presents d.original)
    (hi : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) :
    (B.P x).blocks.map E.swap = (B.P d.original).blocks := by
  obtain ⟨ρ, hr, tr⟩ := hp.1
  obtain ⟨σ, hs, ts⟩ := ho.1
  have hh : aClassOf (swapRep σ) = aClassOf ρ := by
    change swapClass (aClassOf σ) = _
    rw [hs, hr]
    exact d.swapped
  obtain ⟨g, hg⟩ := Quotient.exact hh
  apply blocks_eq hi
  rintro ⟨⟨w,a⟩,z⟩
  rw [Multiset.map_map]
  have ht : Matrix.trace (σ.val ((w,a),z)).val = Matrix.trace (ρ.val ((w,z),a)).val :=
    trace_eq (hg ((w,z),a))
  rw [tr, ts] at ht
  refine Eq.trans ?_ ht.symm
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => E.trace b w a z)

theorem indices (E : SwapTraceCatalog d) (hx : (B.P x).bad = 0)
    (he : (B.P x).blocks.map E.swap = (B.P d.original).blocks) :
    (B.P d.original).bad = 0 ∧ ∃ e : (B.P x).I ≃ (B.P d.original).I,
      ∀ j, (B.P d.original).block (e j) = E.swap ((B.P x).block j) := by
  have hg : (B.P d.original).group = (B.P x).group :=
    B.unique ((B.group_eq _).trans (B.group_eq x).symm)
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, hx, Multiset.map_zero,
    zero_add, add_zero, Multiset.map_map] at he
  have good : (B.P d.original).bad = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro b hb
    have mem : b ∈ Finset.univ.val.map (E.swap ∘ (B.P x).block) := by
      rw [he]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp mem
    apply ((B.P d.original).other _ hb).1
    rw [hg]
    exact E.good _ ((B.P x).good j)
  rw [good, Multiset.map_zero, zero_add, add_zero] at he
  exact ⟨good, match_indices _ _ he⟩

end SwapTraceCatalog

variable {W : Type w} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

namespace StarPacketCase

theorem ambientGood (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) :
    (B.P c.key).bad = 0 := by
  have hi (j : Fin c.pres.t) : j = c.T.j := by
    have h := c.T.one
    exact Fin.ext (by omega)
  apply Multiset.eq_zero_of_forall_notMem
  intro b hb
  apply ((B.P c.key).other _ hb).1
  have hm : b ∈ (B.P c.key).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
  rw [c.pres.blocks] at hm
  simp only [Multiset.mem_add] at hm
  rcases hm with (h|h)|h
  · simp only [ECR.Parameter.blocks,ECR.Catalog.expand,c.blocks.good,Multiset.map_zero,
      zero_add,add_zero] at h
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
    rw [← c.pres.keeps]
    exact (B.P c.key).good _
  · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
    rw [hi j]
    exact hg
  · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
    rw [Function.comp_apply,c.pres.selfDual,hi j]
    exact hg

variable [DecidableEq W] (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)

set_option maxHeartbeats 600000 in
theorem ambientOfTrace (hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (cat : BlockTraceCatalog B) (hp : ∀ x, B.Presents x)
    (row : B.AubertRow D.I c.key) (ha : row.Assigned D.dual)
    (hi : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block c.key.G c.key.field_eq b).val z).val))
    (E : SwapTraceCatalog row.swap)
    (A : TemperedBlockLabels T.L c.blocks.basis row.swap.original c.T.field)
    (fixed : ∀ j, D.I.dual (D.basis (c.ambientName j)) = D.basis (c.ambientName j))
    (middle : ∀ j, ¬Even (B.C.arthurDim ((B.P c.key).block j)) →
      (row.weights j).middle = {D.basis (c.ambientName j)})
    (inj : Function.Injective (B.packet row.swap.original).pairing) :
    ∃ A : JacquetAmbient c T D, A.row = row := by
  have he := E.comparison (hp _) (hp _) hi
  obtain ⟨good,index,hindex⟩ := E.indices (c.ambientGood hg) he
  refine ⟨⟨hg,row,ha,good,index,c.ambientLabelsOfTrace cat row.swap index A ?_,
    A.faithful cat,fun j => E.component _ _ (hindex j),fixed,middle,inj⟩,rfl⟩
  intro j w d
  rw [hindex]
  exact E.trace _ w d 1

end StarPacketCase
end Langlands.Endoscopy.CoTempered
