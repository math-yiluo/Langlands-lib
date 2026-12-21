import Langlands.Endoscopy.CoTempered.StarSwap

/-! # Comparison of the swapped presentation with the tempered occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open scoped Classical

universe u g r i o w t v k l
namespace StarExchange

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

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {W : Type w} {X : StarCaseData.{u,g,r,i,o,w} W} {T : StarKeyData X.D B p}
    {U : StarCaseRealization X T} {L : TableLabels B W} {d : B.Swap p.residual}

private theorem comparison (E : StarExchange U L d)
    (hp : B.Presents p.residual) (ho : B.Presents d.original)
    (hi : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block p.residual.G p.residual.field_eq b).val z).val)) :
    (B.P p.residual).blocks.map E.swap = (B.P d.original).blocks := by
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

private theorem indices (E : StarExchange U L d)
    (he : (B.P p.residual).blocks.map E.swap = (B.P d.original).blocks) :
    (B.P d.original).bad = 0 ∧ ∃ e : (B.P p.residual).I ≃ (B.P d.original).I,
      ∀ j, (B.P d.original).block (e j) = E.swap ((B.P p.residual).block j) := by
  have hg : (B.P d.original).group = (B.P p.residual).group :=
    B.unique ((B.group_eq _).trans (B.group_eq p.residual).symm)
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, U.good, Multiset.map_zero,
    zero_add, add_zero, Multiset.map_map] at he
  have good : (B.P d.original).bad = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro b hb
    have mem : b ∈ Finset.univ.val.map (E.swap ∘ (B.P p.residual).block) := by
      rw [he]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp mem
    apply ((B.P d.original).other _ hb).1
    rw [hg]
    exact E.good _ ((B.P p.residual).good j)
  rw [good, Multiset.map_zero, zero_add, add_zero] at he
  exact ⟨good, match_indices _ _ he⟩

private theorem dual_model (J : B.Duality) {H H' : B.C.G} (h : H = H')
    (c : B.S.Irr H) (c' : B.S.Irr H') (hc : c' = J.dual H' (h ▸ c)) :
    HEq ((B.Y.group H).model (J.dual H c)) ((B.Y.group H').model c') := by
  cases h
  cases hc
  rfl

end StarExchange

set_option maxHeartbeats 800000 in
theorem starSwap : StarSwapStatement.{u,g,r,i,o,w,t,v,k,l} := by
  intro V _ _ K B x p W X T U L R A J ha hp ho hi E basis fixed middle
  obtain ⟨good, e, matchesBlock⟩ := E.indices (E.comparison hp ho hi)
  let D : JacquetSwap U L := {
    I := R, row := A, dual := J, assigned := ha, good := good, index := e
    label := fun j => by rw [E.reads, matchesBlock, E.weil]
    generator := fun j => E.component j _ (matchesBlock j)
    basis := basis, fixed := fixed, middle := middle }
  refine ⟨D, rfl, HEq.rfl, rfl, rfl, ?_, ?_⟩
  · change B.group A.swap.original = X.D.inducing.group
    rw [T.inducing]
    exact congrArg B.Y.group (B.unique ((B.group_eq A.swap.original).trans (B.group_eq p.residual).symm))
  · change HEq ((B.group A.swap.original).model (J.dual _ ((B.packet A.swap.original).label
      (ha.choose.symm T.inducingOcc)))) X.D.inducing.rep
    rw [T.inducing]
    have hh := ha.choose_spec.1 (ha.choose.symm T.inducingOcc)
    rw [Equiv.apply_symm_apply] at hh
    exact StarExchange.dual_model J
      (B.unique ((B.group_eq A.swap.original).trans (B.group_eq p.residual).symm))
      _ _ hh

end Langlands.Endoscopy.CoTempered
