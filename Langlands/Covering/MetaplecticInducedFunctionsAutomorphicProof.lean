import Langlands.Covering.CoveredBlockProductProof
import Langlands.Covering.MetaplecticInducedAnalyticProperties

/-! # Takeda's inclusion of induced functions in the smooth automorphic forms -/

open Langlands.GeneralLinear Langlands.Global

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

section Transformations

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}
  {V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)}
  {φ : coveredLevi p B → ℂ}

local notation "M" => coveredLevi p B
local notation "Hᵢ" => fun i => coveredBlockRationalPowerSubgroup p B n s hs i
local notation "prodH" => coveredBlockProduct p B n s hs

omit [TopologicalSpace E] in
private theorem coveredBlockProduct_one_val : (prodH (1 : ∀ i, Hᵢ i)).val = 1 := by
  rw [coe_coveredBlockProduct]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  rfl

variable (hres : ∀ t : coveredLevi p B,
  (fun h : coveredLeviRationalPowerSubgroup p B n s hs => φ (h.val * t)) ∈
    metaplecticTensorRestriction p B n s hs V)

include hres

omit [TopologicalSpace E] in
private theorem inducedLevi_isGenuine {A : Type w} [Group A] {ι : A →* E}
    {hι : ∀ a, p (ι a) = 1} {ε : A →* ℂˣ} (hr : 0 < r)
    (hV : ∀ i (g : V i), IsGenuine (coveredBlockCoefficient p B ι hι i) ε g.val) :
    IsGenuine (coveredLeviCoefficient p B ι hι) ε φ := by
  classical
  intro a t
  let i := B.coordinateBlock ⟨0, hr⟩
  let x := coveredBlockCoefficient p B ι hι i a
  have hx : x ∈ coveredBlockPowerSubgroup p B n i := by
    change (Matrix.GeneralLinearGroup.det (coveredBlockProjection p B i x)) ∈
      (powMonoidHom (α := Ideles K) n).range
    rw [coveredBlockProjection_coveredBlockCoefficient, map_one]
    exact one_mem _
  let xH : Hᵢ i := ⟨x, le_sup_right (b := coveredBlockPowerSubgroup p B n i) hx⟩
  let h : ∀ j, Hᵢ j := Pi.mulSingle i xH
  have hLift : (prodH h).val = coveredLeviCoefficient p B ι hι a := by
    rw [coe_coveredBlockProduct, ← ordered_prod_ite_single i (coveredLeviCoefficient p B ι hι a)]
    congr 1
    apply congrArg List.ofFn
    funext j
    by_cases hj : j = i
    · subst j
      simp only [h, Pi.mulSingle_eq_same, ite_true]
      rfl
    · simp only [h, Pi.mulSingle_eq_of_ne hj, ite_eq_right hj]
      rfl
  obtain ⟨c, hExp⟩ := exists_blockRestrictionExpansion t (hres t)
  have hOne := hExp (1 : ∀ j, Hᵢ j)
  simp only [coveredBlockProduct_one_val, one_mul, Pi.one_apply, Subgroup.coe_one] at hOne
  rw [← hLift, hExp h, hOne, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q.val j).val (h j).val) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (q.val j).val 1) (Finset.mem_univ i)]
  have hElse : (∏ j ∈ Finset.univ.erase i, (q.val j).val (h j).val) =
      ∏ j ∈ Finset.univ.erase i, (q.val j).val 1 := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [h, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), Subgroup.coe_one]
  have hAt : (q.val i).val (h i).val = (ε a : ℂ) * (q.val i).val 1 := by
    simpa only [h, Pi.mulSingle_eq_same, xH, x, mul_one] using hV i (q.val i) a 1
  rw [hAt, hElse]
  ac_rfl

omit [TopologicalSpace E] in
private theorem inducedLevi_isRationalInvariant
    (hV : ∀ i (g : V i), IsRationalInvariant (coveredBlockRationalLift p B s hs i) g.val) :
    IsLeviRationalInvariant p B s φ := by
  classical
  apply (isLeviRationalInvariant_iff hs φ).2
  intro γ t
  let γᵢ := (B.leviEquiv K).symm γ
  let h (i) : Hᵢ i := ⟨coveredBlockRationalLift p B s hs i (γᵢ i),
    le_sup_left (a := (coveredBlockRationalLift p B s hs i).range) ⟨γᵢ i, rfl⟩⟩
  let L : B.Levi K →* M := (coveredLeviRationalLift p B s hs).comp (B.leviEquiv K).toMonoidHom
  have hLift : (prodH h).val = coveredLeviRationalLift p B s hs γ := calc
    (prodH h).val = L ((List.ofFn fun i => Pi.mulSingle i (γᵢ i)).prod) := by
      rw [coe_coveredBlockProduct, map_list_prod, List.map_ofFn]
      rfl
    _ = coveredLeviRationalLift p B s hs γ := by
      rw [ordered_prod_mulSingle]
      exact congrArg (coveredLeviRationalLift p B s hs) ((B.leviEquiv K).apply_symm_apply γ)
  obtain ⟨c, hExp⟩ := exists_blockRestrictionExpansion t (hres t)
  have hOne := hExp (1 : ∀ i, Hᵢ i)
  simp only [coveredBlockProduct_one_val, one_mul, Pi.one_apply, Subgroup.coe_one] at hOne
  rw [← hLift, hExp h, hOne]
  refine Finset.sum_congr rfl fun q _ => congrArg (c q.val * ·) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa only [mul_one] using hV i (q.val i) (γᵢ i) 1

end Transformations

theorem metaplecticInducedFunctionsAutomorphic :
    MetaplecticInducedFunctionsAutomorphicStatement.{u, v, w} := by
  intro K _ _ r E _ _ _ p B n s hs A _ ι hι ε V hr hp hn hps hc hV φ hφ
  have hforms (i) (g : V i) :
      IsSmoothGenuineAutomorphicForm (coveredBlockProjection p B i)
        (coveredBlockCoefficient p B ι hι i) ε (coveredBlockRationalLift p B s hs i) g.val :=
    (mem_smoothGenuineAutomorphicForms (coveredBlockProjection p B i)
      (coveredBlockCoefficient p B ι hι i) ε (coveredBlockRationalLift p B s hs i) (B.positive i)
      (coveredBlockProjection_isOpenMap hp.isOpenMap i) g.val).mp (hV i g.property)
  obtain ⟨hmul, hsurj⟩ := coveredBlockProduct_mul_surjective K r E p B n s hs hc
  obtain ⟨hcont, hlevel, hsmooth, hres⟩ := (mem_leviInducedFunctions _ _ _).mp hφ
  obtain ⟨hcenter, hgrowth⟩ :=
    inducedLevi_centerFinite_uniformModerateGrowth hr hn hp hps hmul (hsurj hr hps)
      (fun i g => (hforms i g).2.2.2.2.1) (fun i g => (hforms i g).2.2.2.2.2.1)
      (fun i g => (hforms i g).2.2.2.2.2.2) hφ
  exact (mem_smoothGenuineLeviAutomorphicForms p B (coveredLeviCoefficient p B ι hι) ε s
      hr hp.isOpenMap φ).mpr
    ⟨hcont, inducedLevi_isGenuine hres hr (fun i g => (hforms i g).2.1),
      inducedLevi_isRationalInvariant hres (fun i g => (hforms i g).2.2.1),
      hlevel, hsmooth, hcenter, hgrowth⟩

end Langlands.Covering.GenuineAutomorphic
