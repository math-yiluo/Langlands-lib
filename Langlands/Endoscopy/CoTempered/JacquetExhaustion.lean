import Langlands.Endoscopy.CoTempered.JacquetEndpoint

/-! # Exhaustion of the inducing multisegment at degree zero -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure JacquetSegments JacquetGamma JacquetBlocks
open scoped Classical
universe u g r i o w t v k a l

variable {W : Type w}

/-- The weight strings have the same total degree as the Arthur blocks. -/
theorem InitialFamilyShape.degree_strings {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {M : ℕ} {m : W → ℕ}
    {χ : LRep nonarchimedean (weilSubgroup F E) M}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F E) (m b)} {φ : Multiset (W × ℕ)}
    (H : InitialFamilyShape F E χ ρ (initialStrings φ)) : M = dim m φ := by
  obtain ⟨r,b,c,d,e,_,hs,_⟩ := H
  let f : W × ℤ × ℕ → ℕ := fun z => m z.1 * z.2.2
  have he : M = ((initialStrings φ).map f).sum := by
    rw [hs]
    simpa [Fintype.card_sigma, Multiset.map_map, Function.comp_def, f, Finset.sum] using
      (Fintype.card_congr e).symm
  refine he.trans ?_
  clear hs he
  induction φ using Multiset.induction_on with
  | empty => simp [dim, initialStrings]
  | @cons x s ih =>
    rw [initialStrings, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add]
    change _ + ((initialStrings s).map f).sum = _
    rw [ih]
    simp [dim, Function.comp_def, f, mul_comm]

namespace JacquetEndpoint

/-- If the residual parameter is empty the chain consists of the single
length two, and there are no blocks on any other line. -/
theorem chain [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (hz : residualA φ C.ρ C.d C.t C.m = 0) :
    C.d = 2 ∧ C.t = 2 ∧ φ = Multiset.replicate C.m (C.ρ,2) := by
  have h := C.mem C.d le_rfl C.dt rfl
  have hm : 0 < C.m := Multiset.count_pos.mpr h
  have ht : C.d ≠ C.t → φ.count (C.ρ,C.t) = 1 := fun e =>
    C.single _ (lt_of_le_of_ne C.dt e) le_rfl C.parity
  have none := (mem_residualA (m := C.m) (j := (C.ρ,C.d)) rfl hm ht).not.mp
    (by rw [hz]; simp)
  have dt : C.d = C.t := by
    by_contra he
    exact none (.inl ⟨h,fun e => he (congrArg Prod.snd e)⟩)
  have hd : C.d = 2 := by
    have lo := C.hd
    by_contra he
    have hr := (mem_residualA (m := C.m) (j := (C.ρ,C.d-2)) rfl hm ht).mpr
      (.inr ⟨by omega,rfl⟩)
    rw [hz] at hr
    exact Multiset.notMem_zero _ hr
  have bal := balanceA (m := C.m) rfl (C.mem _ C.dt le_rfl C.parity)
  rw [hz,zero_add,removedA,added,ite_eq_right (by omega),add_zero,← dt,hd] at bal
  refine ⟨hd,dt.symm.trans hd,bal.symm.trans ?_⟩
  rw [← Multiset.replicate_one (C.ρ,2), ← Multiset.replicate_add, Nat.sub_add_cancel hm]

variable {Λ : Type l} {S : StandardModules.{g,r,l} Λ}

/-- Total degree before adjoining the reflected pieces. -/
def weight (S : StandardModules.{g,r,l} Λ) (m : HalfMultisegment Λ) : ℕ :=
  (m.map fun s => (S.deg s.ρ).val * s.len.val).sum

theorem weight_zero {m : HalfMultisegment Λ} (h : weight S m = 0) : m = 0 := by
  cases m using Multiset.induction_on with
  | empty => rfl
  | @cons x s =>
    rw [weight, Multiset.map_cons, Multiset.sum_cons] at h
    have := Nat.mul_pos (S.deg x.ρ).pos x.len.pos
    omega

theorem weight_removed (δ : Λ) (d k s : ℕ) (hk : 0 < k) :
    weight S (removed δ d k s) = (S.deg δ).val * (k+s) := by
  simp [weight, removed, seg, ECR.NegativePacking.interval]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp
  ring

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {δ : Λ}

/-- At degree zero there is room for neither a tempered contribution nor a
positive segment outside the string. -/
theorem exhaust (H : JacquetBasisA c C δ) (matchWeil : InitialWeilMatchStatement.{u,w})
    (hz : residualA c.X.φ₀ C.ρ C.d C.t C.m = 0)
    (le : removed δ C.d C.m ((C.t-C.d)/2) ≤ c.mark.hnt.m₀) :
    c.mark.ordinary.key.G.degree = 0 ∧ c.mark.hnt.m₀ = removed δ C.d C.m ((C.t-C.d)/2) := by
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have de : (S.deg δ).val = H.m C.ρ := by
    have eq := JacquetOrdinary.conjugate ((matchWeil c.blocks.basis (c.mark.ordinary.simple δ)
      H.line.simple H.line.source H.line.target).mpr rfl)
    simpa using eq.card_eq
  have da := H.arthur.degree_strings
  rw [dim_residualA (m := C.m) H.m rfl hm C.hd (C.mem _ C.dt le_rfl C.parity) C.dt C.parity.symm,
      hz, show dim H.m 0 = 0 by simp [dim], zero_add, ← de, mul_assoc, ← weight_removed (S := S) δ C.d _ _ hm] at da
  have dl := c.mark.ordinary.decomposes.degree_eq
  rw [Multiset.map_cons, Multiset.sum_cons, degree_paired, Multiset.map_map] at dl
  change c.X.D.factors.n = c.mark.ordinary.key.G.degree + 2 * weight S c.mark.hnt.m₀ at dl
  obtain ⟨m,h⟩ := exists_add_of_le le
  have add : ∀ a b, weight S (a+b) = weight S a + weight S b := by intros; simp [weight]
  rw [h,add] at dl
  have he : weight S m = 0 := by omega
  exact ⟨by omega, by rw [h,weight_zero he,add_zero]⟩

/-- Construct the endpoint gamma models from containment of the removed string. -/
def exhaustedModels (H : JacquetBasisA c C δ) (b : StarMember.{g,r,i,o}) (hb : c.X.D.b = 1)
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (hz : residualA c.X.φ₀ C.ρ C.d C.t C.m = 0)
    (le : removed δ C.d C.m ((C.t-C.d)/2) ≤ c.mark.hnt.m₀) :
    ModelsA c.X (endpoint c.X b hb) C :=
  models H b hb direct ordinary matchWeil sum (exhaust H matchWeil hz le).1 (exhaust H matchWeil hz le).2

end JacquetEndpoint
end Langlands.Endoscopy.CoTempered
