import Langlands.Endoscopy.Classification.BlockSwaps

/-! # At most one involution per added block for component descent -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Presentation
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.Presentation x)

/-- Choose the same index throughout each fibre of the list of GL blocks. -/
def pivot (j : Fin p.t) : Fin p.t :=
  Classical.choose (show ∃ k, p.gl k = p.gl j from ⟨j,rfl⟩)

theorem pivot_gl (j : Fin p.t) : p.gl (p.pivot j) = p.gl j :=
  Classical.choose_spec (show ∃ k, p.gl k = p.gl j from ⟨j,rfl⟩)

theorem pivot_eq {j k : Fin p.t} (e : p.gl j = p.gl k) : p.pivot j = p.pivot k := by
  unfold pivot
  simp only [e]

def retainedGen (k : (B.P p.residual).I) : p.Normalizer :=
  p.residualGen (Multiplicative.ofAdd ((B.P p.residual).family.gen k))

theorem retainedGen_sq (k : (B.P p.residual).I) : p.retainedGen k * p.retainedGen k = 1 := by
  unfold retainedGen
  rw [← map_mul,← ofAdd_add,GoodFamily.gen,← map_add,
    show e k + e k = 0 from funext fun _ => CharTwo.add_self_eq_zero _,map_zero]
  exact map_one _

theorem reflGen_sq (j : Fin p.t) : p.reflGen j * p.reflGen j = 1 := by
  refine Prod.ext (by simp [reflGen]) (Weyl.ext ?_ (by simp [reflGen]))
  funext a
  exact CharTwo.add_self_eq_zero ((Pi.single j 1 : Fin p.t → ZMod 2) a)

theorem reflGen_retained (j : Fin p.t) (hj : B.C.goodType (B.P x).group (p.gl j))
    (k : (B.P p.residual).I) (he : p.gl j = (B.P p.residual).block k) :
    p.componentHom (p.reflGen j) = p.componentHom (p.retainedGen k) := by
  rw [p.componentHom_refl_good j hj,retainedGen,p.componentHom_residual]
  apply congrArg Multiplicative.ofAdd
  change _ = p.blockInclusion.inclusion ((B.P p.residual).family.gen k)
  rw [p.blockInclusion.inclusion_gen]
  apply GoodFamily.gen_eq
  exact (p.inserts ⟨j,hj⟩ false).trans (he.trans (p.keeps k).symm)

/-- At the chosen index use a bad reflection, a retained reflection corrected by
its residual generator, or the identity for a new good type. -/
def pivotRelation (j : Fin p.t) : p.Normalizer :=
  if B.C.goodType (B.P x).group (p.gl j) then
    if h : ∃ k, p.gl j = (B.P p.residual).block k then p.reflGen j * p.retainedGen h.choose
    else 1
  else p.reflGen j

theorem pivotRelation_spec (j : Fin p.t) : p.componentHom (p.pivotRelation j) = 1 ∧
    p.pivotRelation j * p.pivotRelation j = 1 := by
  unfold pivotRelation
  split
  next hj =>
    split
    next h =>
      let k := h.choose
      have comm : p.retainedGen k * p.reflGen j = p.reflGen j * p.retainedGen k := by
        refine Prod.ext ?_ ?_ <;> simp [retainedGen,residualGen,reflGen]
      constructor
      · rw [map_mul,p.reflGen_retained j hj k h.choose_spec,← map_mul,p.retainedGen_sq,map_one]
      · rw [mul_assoc,← mul_assoc (p.retainedGen k),comm,mul_assoc (p.reflGen j),
          p.retainedGen_sq,mul_one,p.reflGen_sq]
    next => simp
  next hj => exact ⟨p.componentHom_refl_bad j hj,p.reflGen_sq j⟩

/-- Each other position is compared to its chosen index by a single swap. -/
def kernelRelation (j : Fin p.t) : p.Normalizer :=
  if p.pivot j = j then p.pivotRelation j else p.permGen (p.blockSwap (p.pivot_gl j))

theorem kernelRelation_spec (j : Fin p.t) : p.componentHom (p.kernelRelation j) = 1 ∧
    p.kernelRelation j * p.kernelRelation j = 1 := by
  unfold kernelRelation
  split
  · exact p.pivotRelation_spec j
  · refine ⟨p.componentHom_perm _,?_⟩
    rw [← map_mul,show p.blockSwap (p.pivot_gl j) * p.blockSwap (p.pivot_gl j) = 1 from
      Subtype.ext (Equiv.swap_mul_self _ _),map_one]

/-- Indices with trivial relations cost no tests. -/
def kernelChecks : Finset p.componentHom.ker :=
  (Finset.univ.image fun j => (⟨p.kernelRelation j,(p.kernelRelation_spec j).1⟩ :
    p.componentHom.ker)).erase 1

theorem kernelChecks_card : p.kernelChecks.card ≤ p.t := by
  unfold kernelChecks
  exact Finset.card_erase_le.trans (Finset.card_image_le.trans (by simp))

theorem kernelChecks_sq (h) (hh : h ∈ p.kernelChecks) : h * h = 1 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hh).2
  exact Subtype.ext (p.kernelRelation_spec j).2

variable {H : Type t} [Monoid H] (ρ : p.Normalizer →* H)

private theorem swaps_of_pivots (h : ∀ j, ρ (p.kernelRelation j) = 1)
    (j k : Fin p.t) (he : p.gl j = p.gl k) : ρ (p.permGen (p.blockSwap he)) = 1 := by
  have star (a : Fin p.t) : ρ (p.permGen (p.blockSwap (p.pivot_gl a))) = 1 := by
    by_cases ha : p.pivot a = a
    · have hz : p.blockSwap (p.pivot_gl a) = 1 := by
        apply Subtype.ext
        change Equiv.swap (p.pivot a) a = 1
        rw [ha,Equiv.swap_self]; rfl
      rw [hz,map_one,map_one]
    · simpa only [kernelRelation,ite_eq_right ha] using h a
  have hk := p.pivot_eq he
  by_cases eq : k = j
  · have hz : p.blockSwap he = 1 := by
      apply Subtype.ext
      change Equiv.swap j k = 1
      rw [eq,Equiv.swap_self]; rfl
    rw [hz,map_one,map_one]
  by_cases same : k = p.pivot j
  · have e' : p.blockSwap he = p.blockSwap (p.pivot_gl j) := by
      apply Subtype.ext
      change Equiv.swap j k = Equiv.swap (p.pivot j) j
      rw [same,Equiv.swap_comm]
    rw [e',star]
  have e' : p.blockSwap he = p.blockSwap (p.pivot_gl j) * p.blockSwap (p.pivot_gl k) *
      p.blockSwap (p.pivot_gl j) := by
    apply Subtype.ext
    change Equiv.swap j k = Equiv.swap (p.pivot j) j * Equiv.swap (p.pivot k) k *
      Equiv.swap (p.pivot j) j
    rw [← hk,Equiv.swap_comm (p.pivot j) k,Equiv.swap_mul_swap_mul_swap same eq]
  rw [e',map_mul,map_mul,map_mul,map_mul,star,star,one_mul,one_mul]

private theorem pivot_retained {j : Fin p.t} (hj : B.C.goodType (B.P x).group (p.gl j))
    (k : (B.P p.residual).I) (he : p.gl j = (B.P p.residual).block k) :
    p.pivotRelation j = p.reflGen j * p.retainedGen k := by
  have hk : ∃ k, p.gl j = (B.P p.residual).block k := ⟨k,he⟩
  rw [pivotRelation,ite_eq_left hj,dite_eq_left hk]
  have e : (B.P p.residual).family.gen hk.choose = (B.P p.residual).family.gen k :=
    GoodFamily.gen_eq _ (hk.choose_spec.symm.trans he)
  rw [retainedGen,retainedGen,e]

/-- The finite checks detect triviality of the entire component kernel in an arbitrary
monoid action. The full kernel can have many more elements than the number of blocks. -/
theorem kernelChecks_iff : (∀ n ∈ p.kernelChecks, ρ n.val = 1) ↔
    ∀ n, p.componentHom n = 1 → ρ n = 1 := by
  refine ⟨fun tests => ?_,fun h n _ => h n n.property⟩
  have h (j) : ρ (p.kernelRelation j) = 1 := by
    let n : p.componentHom.ker := ⟨p.kernelRelation j,(p.kernelRelation_spec j).1⟩
    by_cases hn : n = 1
    · change ρ n.val = 1
      rw [hn]; exact map_one _
    · exact tests n (Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
  have rep (j k : Fin p.t) (e : p.gl j = p.gl k) : ρ (p.reflGen j) = ρ (p.reflGen k) := by
    have a := congrArg ρ (p.swap_refl e)
    rwa [map_mul,map_mul,p.swaps_of_pivots ρ h j k e,one_mul,mul_one] at a
  have root (j : Fin p.t) : ρ (p.pivotRelation (p.pivot j)) = 1 := by
    simpa only [kernelRelation,ite_eq_left (p.pivot_eq (p.pivot_gl j))] using h (p.pivot j)
  apply (p.reflectionRelations_iff ρ).mp
  refine ⟨p.perm_of_swaps ρ (fun {_ _} _ e => p.swaps_of_pivots ρ h _ _ e),?_,rep,?_⟩
  · intro j hj
    rw [← rep _ j (p.pivot_gl j)]
    have hn : ¬ B.C.goodType (B.P x).group (p.gl (p.pivot j)) := by rw [p.pivot_gl]; exact hj
    simpa only [pivotRelation,ite_eq_right hn] using root j
  intro j hj k he
  have hg : B.C.goodType (B.P x).group (p.gl (p.pivot j)) := by rw [p.pivot_gl]; exact hj
  have eq := root j
  rw [p.pivot_retained hg k ((p.pivot_gl j).trans he),map_mul,rep _ j (p.pivot_gl j)] at eq
  have e := congrArg (· * ρ (p.retainedGen k)) eq
  rwa [mul_assoc,← map_mul,p.retainedGen_sq,map_one,mul_one,one_mul] at e

end Langlands.Endoscopy.Classification.PacketTable.Presentation
