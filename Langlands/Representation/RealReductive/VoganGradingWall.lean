import Langlands.Representation.RealReductive.VoganFixedRootLine
import Langlands.Representation.RealReductive.ChamberPointRootKernel

/-! # The centralizer of a generic point on a restricted root hyperplane -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.ParabolicPair
open private mem_iSup_rootSpace_vanishing from Langlands.Representation.RealReductive.ChamberPointRootKernel
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {α β : Module.Dual ℝ P.splitPart}
local notation "L" => R.lieAlgebra

/-- A point of the wall where only roots proportional to `α` vanish. -/
def IsGenericWallPoint (P : ParabolicPair R) (α : Module.Dual ℝ P.splitPart) (H : P.splitPart) : Prop :=
  α H = 0 ∧ ∀ β, P.IsRoot β → β H = 0 → ∃ r : ℝ, β = r • α

theorem exists_genericWallPoint (ha : α ≠ 0) : ∃ H, P.IsGenericWallPoint α H := by
  let I := {β : Module.Dual ℝ P.splitPart | P.IsRoot β ∧ ∃ z ∈ LinearMap.ker α, β z ≠ 0}
  have : Finite I := ((P.finite_rootSpace_ne_bot.subset (fun _ h => h.1.2)) : I.Finite).to_subtype
  obtain ⟨H,hH,h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (LinearMap.ker α) (fun β : I => β.val) (fun β => β.property.2)
  refine ⟨H,hH,fun β hb he => ?_⟩
  have hk (z : P.splitPart) (hz : α z = 0) : β z = 0 := by
    by_contra hn
    exact h ⟨β,hb,z,hz,hn⟩ he
  obtain ⟨z,hz⟩ : ∃ z, α z ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  refine ⟨β z / α z,LinearMap.ext fun y => ?_⟩
  have hh := hk (y - (α y / α z) • z) (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
  rw [LinearMap.smul_apply,smul_eq_mul,hh]
  ring

private theorem positive_multiple (hp : P.IsMinimal) (ha : P.IsReducedRoot α)
    {r : ℝ} (hr : 0 < r) (hb : P.IsRoot (r • α)) : r = 1 ∨ r = 2 := by
  let D := P.rootTriple hp ha.1
  let E := P.rootTriple hp hb
  obtain ⟨k,hk⟩ := D.coroot_integral hb
  obtain ⟨l,hl⟩ := E.coroot_integral ha.1
  rw [LinearMap.smul_apply,smul_eq_mul,D.coroot_value] at hk
  have he := E.coroot_value
  rw [LinearMap.smul_apply,smul_eq_mul,hl] at he
  have hk0 : 0 < k := by exact_mod_cast (show 0 < (k : ℝ) by linarith)
  have hk4 : k ≤ 4 := by exact_mod_cast (show (k : ℝ) ≤ 4 by linarith [P.root_multiple_le_two hp ha.1 hb])
  have hkl : k * l = 4 := by
    have h : (k : ℝ) * l = 4 := by rw [← hk]; nlinarith
    exact_mod_cast h
  interval_cases k
  · have h : r = 1/2 := by norm_num at hk; linarith
    exact (ha.2 (h ▸ hb)).elim
  · left; norm_num at hk; linarith
  · omega
  · right; norm_num at hk; linarith

theorem IsGenericWallPoint.roots {H : P.splitPart} (hh : P.IsGenericWallPoint α H)
    (hp : P.IsMinimal) (ha : P.IsReducedRoot α) (hb : P.IsRoot β) (he : β H = 0) :
    β = α ∨ β = -α ∨ β = (2 : ℝ) • α ∨ β = -((2 : ℝ) • α) := by
  obtain ⟨r,rfl⟩ := hh.2 β hb he
  rcases lt_trichotomy r 0 with hn|hz|ht
  · have h := P.isRoot_neg hb
    rw [← neg_smul r α] at h
    rcases positive_multiple hp ha (neg_pos.mpr hn) h with h1|h2
    · rw [neg_eq_iff_eq_neg.mp h1,neg_smul (1 : ℝ) α,one_smul]; exact Or.inr (Or.inl rfl)
    · rw [neg_eq_iff_eq_neg.mp h2,neg_smul (2 : ℝ) α]; exact Or.inr (Or.inr (Or.inr rfl))
  · exact (hb.1 (by rw [hz,zero_smul])).elim
  · rcases positive_multiple hp ha ht hb with h1|h2
    · rw [h1,one_smul]; exact Or.inl rfl
    · rw [h2]; exact Or.inr (Or.inr (Or.inl rfl))

private theorem neg_root_preimage {x : A} (hx : x ∈ P.rootSpace (-β)) :
    ∃ y : L, (y : A) ∈ P.rootSpace β ∧ (R.lieCartan y : A) = x := by
  let y : L := ⟨x,(P.mem_rootSpace.mp hx).1⟩
  have h := CoefficientShift.lieCartan_mem_rootSpace P (Y := y) hx
  rw [neg_neg] at h
  exact ⟨R.lieCartan y,h,by simp [y]⟩

set_option maxHeartbeats 500000 in
theorem IsGenericWallPoint.decompose {H : P.splitPart} (hh : P.IsGenericWallPoint α H)
    (hp : P.IsMinimal) (ha : P.IsReducedRoot α) {y : L} (hy : Commute (H : A) (y : A)) :
    ∃ z u v s t : L, (z : A) ∈ P.rootSpace 0 ∧ (u : A) ∈ P.rootSpace α ∧
      (v : A) ∈ P.rootSpace α ∧ (s : A) ∈ P.rootSpace ((2 : ℝ) • α) ∧
      (t : A) ∈ P.rootSpace ((2 : ℝ) • α) ∧ y = z + (u + R.lieCartan v) + (s + R.lieCartan t) := by
  let W (β : Module.Dual ℝ P.splitPart) := P.rootSpace β ⊔ P.rootSpace (-β)
  let b := (2 : ℝ) • α
  have hle : (⨆ β : Module.Dual ℝ P.splitPart, ⨆ (_ : β H = 0), P.rootSpace β) ≤
      P.rootSpace 0 ⊔ W α ⊔ W b := by
    refine iSup₂_le fun β he => ?_
    by_cases hβ : β = 0
    · exact hβ.symm ▸ le_sup_left.trans le_sup_left
    by_cases hz : P.rootSpace β = ⊥
    · rw [hz]; exact bot_le
    rcases hh.roots hp ha ⟨hβ,hz⟩ he with rfl|rfl|rfl|rfl
    · exact le_sup_left.trans (le_sup_right.trans le_sup_left)
    · exact le_sup_right.trans (le_sup_right.trans le_sup_left)
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  have hm := hle (mem_iSup_rootSpace_vanishing P (H := H) y.property hy)
  obtain ⟨m,hm,n,hn,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨z,hz,p,hp',hm'⟩ := Submodule.mem_sup.mp hm
  obtain ⟨u,hu,v,hv,he'⟩ := Submodule.mem_sup.mp hp'
  obtain ⟨s,hs,t,ht,he''⟩ := Submodule.mem_sup.mp hn
  obtain ⟨V,hV,hv'⟩ := neg_root_preimage hv
  obtain ⟨T,hT,ht'⟩ := neg_root_preimage ht
  refine ⟨⟨z,(P.mem_rootSpace.mp hz).1⟩,⟨u,(P.mem_rootSpace.mp hu).1⟩,V,
    ⟨s,(P.mem_rootSpace.mp hs).1⟩,T,hz,hu,hV,hs,hT,Subtype.ext ?_⟩
  change (y : A) = z + (u + (R.lieCartan V : A)) + (s + (R.lieCartan T : A))
  rw [hv',ht',he',he'',hm',he]

end Langlands.RealReductive.ParabolicPair
