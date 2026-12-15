import Langlands.Representation.RealReductive.CartanFlagDiscriminantStatement
import Langlands.Representation.RealReductive.CartanWeylDiscriminant

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

set_option maxHeartbeats 600000 in
private theorem minor_of_shift {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    [Fintype ι] (b : Basis ι ℂ V) (w : ι → ℝ) (p : ι → Prop) [Fintype (Subtype p)]
    (T : Module.End ℂ V) (c : ι → ℂ)
    (hs : ∀ i, p i → T (b i) - c i • b i ∈ Fgt b w (w i)) :
    coordinateMinor b p T = ∏ i : Subtype p, c i.val := by
  classical
  let S : Module.End ℂ V := 1 + (T - 1) * proj b p
  let a := fun i => if p i then c i else 1
  have ha (i) : S (b i) - a i • b i ∈ Fgt b w (w i) := by
    dsimp only [S, a]
    rw [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, proj_basis]
    split_ifs with hi
    · simpa only [LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel] using hs i hi
    · simp
  have hw (i) : a i • b i ∈ Wt b w (w i) := Submodule.smul_mem _ _ (basis_mem_supp b rfl)
  have hu : IsUpper b w S := by
    intro j
    have hj : S (b j) - a j • b j ∈ Fge b w (w j) := supp_mono b (fun _ hi => le_of_lt hi) (ha j)
    have hm := (Fge b w (w j)).add_mem hj ((Fge b w (w j)).smul_mem (a j) (basis_mem_supp b le_rfl))
    rwa [sub_add_cancel] at hm
  have hg (j) : gr b w S (b j) = a j • b j := by
    have he := projEq_eq_zero b w (ha j)
    rw [map_sub, projEq_eq_self b w (hw j)] at he
    rw [gr_basis, sub_eq_zero.mp he]
  have hm : LinearMap.toMatrix b b (gr b w S) = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, hg, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  change LinearMap.det S = _
  rw [← hu.det_gr, ← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal]
  exact (Finset.prod_filter p c).symm.trans
    (Finset.prod_subtype _ (fun i => by simp) c)

namespace RealReductiveGroup.CartanRootFrame.Gallery

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {B : R.CartanRootFrame h} {f : Dual ℝ (h →ₗ[ℝ] ℂ)} (W : B.Gallery f)
  (g : R.cartanSubgroup h) (T : (Module.End ℂ R.complexLieAlgebra)ˣ)

local notation "L" => R.complexLieAlgebra
local notation "w" => f ∘ B.root
local notation "D" => (R.complexAdjoint ((g : R.zeroGroup) : G) : Module.End ℂ L)

private theorem minors (hh : R.IsThetaStableCartan h) (ht : IsUpper B.b (w) T.val)
    (hg : gr B.b (w) T.val = D) :
    let χ := fun i => (R.cartanRootCharacter h (B.root (W.order i).val) g : ℂ)
    B.positiveMinor f T.val = ∏ i, χ i ∧ B.flagMinor f T = ∏ i, (1 - χ i) := by
  classical
  intro χ
  let c := fun j => (R.cartanRootCharacter h (B.root j) g : ℂ)
  have hc (j) (hj : B.root j ≠ 0) : gr B.b (w) T.val (B.b j) = c j • B.b j := by
    rw [hg]
    exact B.diagonal g j hj
  have hw (j) : B.b j ∈ Wt B.b (w) ((w) j) := basis_mem_supp B.b rfl
  constructor
  · refine (minor_of_shift B.b (w) (fun j => 0 < f (B.root j)) T.val c ?_).trans
      (Fintype.prod_equiv W.order χ _ (fun _ => rfl)).symm
    intro j hj
    have hn : B.root j ≠ 0 := by intro he; rw [he, map_zero] at hj; exact lt_irrefl _ hj
    rw [← hc j hn]
    exact ht.sub_gr_mem (hw j)
  · let m := fun j => 1 - (c j)⁻¹
    refine (minor_of_shift B.b (w) (fun j => f (B.root j) < 0) (1 - (T⁻¹).val) m ?_).trans
      (Fintype.prod_equiv W.opposite (fun i => 1 - χ i) _ ?_).symm
    · intro j hj
      have hn : B.root j ≠ 0 := by intro he; rw [he, map_zero] at hj; exact lt_irrefl _ hj
      have he := LinearMap.congr_fun (gr_mul_gr_inv ht).2 (B.b j)
      rw [Module.End.mul_apply, hc j hn, map_smul, Module.End.one_apply] at he
      have hnz : c j ≠ 0 := (R.cartanRootCharacter h (B.root j) g).ne_zero
      have hg' := (inv_smul_eq_iff₀ hnz).mpr he.symm
      have hm := ht.inv.sub_gr_mem (hw j)
      rw [← hg'] at hm
      dsimp only [m]
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_smul, one_smul,
        show B.b j - (T⁻¹).val (B.b j) - (B.b j - (c j)⁻¹ • B.b j) =
          -((T⁻¹).val (B.b j) - (c j)⁻¹ • B.b j) by abel]
      exact neg_mem hm
    · intro i
      dsimp only [χ, m, c]
      rw [W.pair, cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh),
        Units.val_inv_eq_inv_val, inv_inv]

private theorem root_product (hh : R.IsThetaStableCartan h)
    (hf : Set.InjOn f (insert 0 (Set.range B.root))) :
    let χ := fun i => (R.cartanRootCharacter h (B.root (W.order i).val) g : ℂ)
    (R.weylDiscriminant ((g : R.zeroGroup) : G) : ℂ) = ∏ i, (1 - χ i) * (1 - (χ i)⁻¹) := by
  classical
  let a := fun i => B.root (W.order i).val
  let P := Finset.univ.image a
  have ha (i) : R.IsCartanRoot h (a i) := by
    have hp : 0 < f (a i) := (W.order i).property
    refine ⟨fun h => ?_, (R.cartanRootSpace h _).ne_bot_iff.mpr
      ⟨_, B.mem _, B.b.ne_zero _⟩⟩
    rw [h, map_zero] at hp
    exact lt_irrefl _ hp
  have hinj : Function.Injective a := by
    intro i j he
    exact W.order.injective (Subtype.ext ((B.unique _ (ha j)).unique he rfl))
  have hp (α) : α ∈ P ↔ R.IsCartanRoot h α ∧ 0 < f α := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨ha i, (W.order i).property⟩
    · rintro ⟨hr, ht⟩
      obtain ⟨j, hj⟩ := (B.unique α hr).exists
      obtain ⟨i, hi⟩ := W.order.surjective ⟨j, hj.symm ▸ ht⟩
      exact ⟨i, Finset.mem_univ _, by dsimp only [a]; rw [hi]; exact hj⟩
  have hneg (α) (hr : R.IsCartanRoot h α) : R.IsCartanRoot h (-α) := by
    obtain ⟨j, hj⟩ := (B.unique α hr).exists
    have hd := (complexDagger_mem_neg_and_ne_zero (daggerLie_mem_of_isThetaStableCartan hh)
      (B.mem j) (B.b.ne_zero j))
    rw [hj] at hd
    refine ⟨neg_ne_zero.mpr hr.1, (R.cartanRootSpace h _).ne_bot_iff.mpr ⟨_, hd.1, ?_⟩⟩
    intro he
    exact hd.2 (by rw [he, map_zero])
  have hP : R.IsCartanPositiveSystem h P := by
    refine ⟨fun α => ?_, fun α ha hn => ?_, fun α ha β hb hs => ?_⟩
    · rw [hp, hp]
      constructor
      · intro hr
        obtain ⟨j, hj⟩ := (B.unique α hr).exists
        have hn : f α ≠ 0 := fun he => hr.1 (hf (Set.mem_insert_of_mem _ ⟨j, hj⟩)
          (Set.mem_insert _ _) (he.trans (map_zero f).symm))
        rcases lt_or_gt_of_ne hn with hn | hn
        · exact Or.inr ⟨hneg _ hr, by rw [map_neg]; exact neg_pos.mpr hn⟩
        · exact Or.inl ⟨hr, hn⟩
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩)
        · exact hr
        · simpa only [neg_neg] using hneg _ hr
    · have ht := ((hp _).mp hn).2
      rw [map_neg] at ht
      exact not_lt.mpr (neg_nonpos.mpr ((hp _).mp ha).2.le) ht
    · exact (hp _).mpr ⟨hs, by rw [map_add]; exact add_pos ((hp _).mp ha).2 ((hp _).mp hb).2⟩
  exact (weylDiscriminant_eq_rootProduct hh hP g).trans (Finset.prod_image hinj.injOn)

end RealReductiveGroup.CartanRootFrame.Gallery

/-- The negative flag determinant and the initial positive minor give the
Weyl discriminant, including at a singular Cartan element. -/
theorem cartanFlagDiscriminant {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanFlagDiscriminantStatement R := by
  intro h hh B f hf W g T ht hg χ
  obtain ⟨hp, hn⟩ := W.minors g T hh ht hg
  refine ⟨hp, hn, ?_⟩
  rw [hp, hn, ← Real.norm_eq_abs, ← Complex.norm_real, W.root_product g hh hf,
    norm_prod, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hz : χ i ≠ 0 := (R.cartanRootCharacter h (B.root (W.order i).val) g).ne_zero
  have he : ‖1 - (χ i)⁻¹‖ * ‖χ i‖ = ‖1 - χ i‖ := by
    rw [← norm_mul, sub_mul, one_mul, inv_mul_cancel₀ hz, norm_sub_rev]
  change ‖1 - χ i‖ ^ 2 = ‖(1 - χ i) * (1 - (χ i)⁻¹)‖ * ‖χ i‖
  rw [norm_mul, mul_assoc, he, sq]

end Langlands.RealReductive
