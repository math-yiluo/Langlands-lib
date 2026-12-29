import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactor

namespace Langlands.Endoscopy.SimultaneousTransfer.Bifactor
open Principal
universe u v w
variable {F : Type u} [Field F]

private theorem transport_eq {r s : RootTerm F} (h : Transport r s) : r.value = s.value := by
  obtain ⟨e,ht,hd,hn,ha,hχ⟩ := h
  unfold RootTerm.value
  apply hχ
  simp only [Units.val_mk0,rootArgument,ht,hd]
  split_ifs <;> simp only [map_one,map_add,map_div₀,map_sub,map_pow,hn,ha]

private theorem trivial_value (r : RootTerm F) (h : r.χ = 1 ∨ r.dualNorm = 1) : r.value = 1 := by
  unfold RootTerm.value
  rcases h with h | h
  · rw [h]; rfl
  · have he : Units.mk0 _ r.nonzero = (1 : r.Kˣ) := by
      ext
      simp [rootArgument,h]
    rw [he,map_one]

private theorem restriction_eq {r s : RootProduct F} (h : RootRestriction r s) :
    r.deltaII = s.deltaII := by
  classical
  obtain ⟨i,hi,τ,ht,hf,hp⟩ := h
  have hx : (∏ j : {j // j ∉ Set.range i}, (s.term j.val).value) = 1 := by
    have he (j) (h : τ j = j) := trivial_value _ (hf j h)
    refine Finset.prod_involution (fun j _ => τ j) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun j _ => ht j)
    · intro j _
      by_cases h : τ j = j
      · rw [h,he j h,one_mul]
      · exact hp j h
    · exact fun j _ h h' => h (he j h')
  unfold RootProduct.deltaII
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ Set.range i)
    (fun j => (s.term j).value),hx,mul_one]
  let e : r.Orbit ≃ {j // j ∈ Set.range i} := Equiv.ofInjective i i.injective
  let : Fintype {j // j ∈ Set.range i} := Subtype.fintype (fun j => j ∈ Set.range i)
  exact Fintype.prod_equiv e (fun a => (r.term a).value)
    (fun j => (s.term j.val).value) fun a => transport_eq (hi a)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem pairing_eq {p q : PairingTerm F} (h : PairingRestriction p q) :
    p.deltaImp = q.deltaImp := by
  obtain ⟨f,g,hn,⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have hu' := q.geometric_cycle
  have hv' := p.dual_cycle
  rw [hu] at hu'
  rw [hv] at hv'
  unfold PairingTerm.deltaImp
  rw [hu,hv,p.pairing.change_right _ _ v p.geometric_cycle (g.cycle q.dual_cycle) hv',
    q.pairing.change_left _ _ u (f.cycle p.geometric_cycle) q.dual_cycle hu',
    hn _ _ p.geometric_cycle q.dual_cycle]

theorem leviBifactor : LeviBifactorStatement.{u,v,w} := by
  intro F _ _ _ _ D E b B R hr hp
  have he : ∀ x y, R x y → ∀ x' y', R x' y' → b.relative x x' = B.relative y y' := by
    intro x y h x' y' h'
    unfold relative
    rw [restriction_eq (hr _ _ h), restriction_eq (hr _ _ h'), pairing_eq (hp _ _ h _ _ h')]
  refine ⟨he,?_⟩
  rintro δ Δ c hδ hΔ ⟨a,d,h,hd⟩ x y hx
  have ht := (hδ x a).trans ((he x y hx a d h).trans (hΔ y d).symm)
  rw [hd] at ht
  calc
    δ x = δ x * (c * Δ d)⁻¹ * (c * Δ d) := (inv_mul_cancel_right _ _).symm
    _ = c * Δ y := by rw [ht, mul_comm c (Δ d), ← mul_assoc, inv_mul_cancel_right, mul_comm]

end Langlands.Endoscopy.SimultaneousTransfer.Bifactor
