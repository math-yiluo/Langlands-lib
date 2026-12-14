import Langlands.Representation.RealReductive.CartanTriangularityStatement
import Langlands.Representation.RealReductive.CartanRootSpaceDimension
import Langlands.Representation.RealReductive.CartanRootAction

open Module Langlands.LinearAlgebra.WeightedBasis
open scoped TensorProduct
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace RealReductiveGroup.CartanRootFrame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ))

local notation "L" => R.complexLieAlgebra
local notation "w" => f ∘ B.root

/-- The real weight of a joint eigenvector is obtained by evaluating its label. -/
theorem root_le_wt (α : h →ₗ[ℝ] ℂ) : R.cartanRootSpace h α ≤ Wt B.b w (f α) := by
  rw [B.space]
  exact supp_mono B.b fun i hi => congrArg f hi

private theorem lowest_label (hh : R.IsThetaStableCartan h) (T : Module.End ℂ L)
    (hl : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) (ht : B.FixesModuloPositive f T)
    {α : h →ₗ[ℝ] ℂ} {x : L} (hx : x ∈ R.cartanRootSpace h α)
    (i) (hi : B.b.repr (T x) i ≠ 0) (hm : T x ∈ Fge B.b w ((w) i)) : B.root i = α := by
  classical
  apply LinearMap.ext
  intro Y
  let y : L := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
  have hy : y ∈ R.cartanRootSpace h 0 := by
    rw [R.mem_cartanRootSpace]
    intro W
    have hb : ⁅(W : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan hh.1 W.2 Y.2).eq)
    simp [y, LieAlgebra.ExtendScalars.bracket_tmul, hb]
  have e : (B.b.coord i).comp (LieAlgebra.ad ℂ L y) = B.root i Y • B.b.coord i := by
    apply B.b.ext
    intro j
    change B.b.repr ⁅y, B.b j⁆ i = B.root i Y * B.b.repr (B.b j) i
    rw [show ⁅y, B.b j⁆ = B.root j Y • B.b j from (R.mem_cartanRootSpace h).mp (B.mem j) Y,
      map_smul, Finsupp.smul_apply, smul_eq_mul, B.b.repr_self, Finsupp.single_apply]
    split <;> simp_all only [mul_zero, mul_one]
  have ex : B.b.repr ⁅y, T x⁆ i = B.root i Y * B.b.repr (T x) i := LinearMap.congr_fun e (T x)
  have hpos := (B.graded f).lie_mem_fgt_left (ht y hy) hm
  rw [zero_add] at hpos
  have hz := hpos i (lt_irrefl _)
  rw [sub_lie, ← hl, show ⁅y, x⁆ = α Y • x from (R.mem_cartanRootSpace h).mp hx Y,
    map_smul, map_sub, Finsupp.sub_apply, ex, map_smul, Finsupp.smul_apply, smul_eq_mul] at hz
  exact mul_right_cancel₀ hi (sub_eq_zero.mp hz).symm

private theorem upper_of_test (hh : R.IsThetaStableCartan h) (T : Module.End ℂ L)
    (hl : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) (ht : B.FixesModuloPositive f T) : IsUpper B.b w T := by
  classical
  intro j i hi
  by_contra hn
  let s := (B.b.repr (T (B.b j))).support
  have his : i ∈ s := Finsupp.mem_support_iff.mpr hn
  obtain ⟨k, hk, hkmin⟩ := s.exists_min_image (w) ⟨i, his⟩
  have hm : T (B.b j) ∈ Fge B.b w ((w) k) := by
    intro l hl'
    by_contra hn'
    exact hl' (hkmin l (Finsupp.mem_support_iff.mpr hn'))
  have he := B.lowest_label f hh T hl ht (B.mem j) k (Finsupp.mem_support_iff.mp hk) hm
  exact hi (le_trans (le_of_eq (congrArg f he.symm)) (hkmin i his))

private theorem graded_root (hh : R.IsThetaStableCartan h) (T : Module.End ℂ L)
    (hl : ∀ x y, T ⁅x, y⁆ = ⁅T x, T y⁆) (ht : B.FixesModuloPositive f T)
    (α : h →ₗ[ℝ] ℂ) (x : L) (hx : x ∈ R.cartanRootSpace h α) :
    gr B.b w T x ∈ R.cartanRootSpace h α := by
  classical
  have hw := B.root_le_wt f α hx
  rw [← projEq_apply T hw, B.space]
  intro i hi
  rw [repr_proj]
  split_ifs with he
  · by_contra hn
    have hm := (B.upper_of_test f hh T hl ht).mapsTo_fge (wt_le_fge hw)
    exact hi (B.lowest_label f hh T hl ht hx i hn (he.symm ▸ hm))
  · rfl

private theorem graded_fixed_iff (T : Module.End ℂ L) (hu : IsUpper B.b w T) :
    B.FixesModuloPositive f T ↔ ∀ y ∈ R.cartanRootSpace h 0, gr B.b w T y = y := by
  have hw : R.cartanRootSpace h 0 ≤ Wt B.b w 0 := by simpa using B.root_le_wt f 0
  constructor
  · intro ht y hy
    have e := projEq_eq_zero B.b (w) (ht y hy)
    rw [map_sub, projEq_apply T (hw hy), projEq_eq_self B.b (w) (hw hy)] at e
    exact sub_eq_zero.mp e
  · intro he y hy
    have hm := hu.sub_gr_mem (hw hy)
    rwa [he y hy] at hm

private theorem gr_preserves_label (hf : Set.InjOn f (insert 0 (Set.range B.root)))
    (P : Module.End ℂ L) (i) : gr B.b w P (B.b i) ∈ R.cartanRootSpace h (B.root i) := by
  rw [B.space]
  refine supp_mono B.b (p := fun j => (w) j = (w) i) (fun j hj => ?_)
    (gr_mem_wt B.b (w) P (basis_mem_supp B.b rfl))
  exact hf (Set.mem_insert_of_mem _ ⟨j, rfl⟩) (Set.mem_insert_of_mem _ ⟨i, rfl⟩) hj

private theorem diagonal_conjugate (hh : R.IsThetaStableCartan h)
    (hf : Set.InjOn f (insert 0 (Set.range B.root))) (p : (Module.End ℂ L)ˣ)
    (hp : IsUpper B.b w p) (g : R.cartanSubgroup h) :
    let D : Module.End ℂ L := R.complexAdjoint ((g : R.zeroGroup) : G)
    let T : Module.End ℂ L := p.val * D * (p⁻¹).val
    B.FixesModuloPositive f T ∧ IsUpper B.b w T ∧ gr B.b w T = D := by
  intro D T
  have hscalar (i) : ∃ c : ℂ, ∀ x ∈ R.cartanRootSpace h (B.root i), D x = c • x := by
    by_cases hi : B.root i = 0
    · rw [hi]
      refine ⟨1, fun x hx => ?_⟩
      rw [one_smul]
      exact complexAdjoint_eq_self_of_mem_zeroRootSpace hh.1 g hx
    · have hα : R.IsCartanRoot h (B.root i) :=
        ⟨hi, (R.cartanRootSpace h _).ne_bot_iff.mpr ⟨_, B.mem i, B.b.ne_zero i⟩⟩
      exact ⟨_, fun _ hx => complexAdjoint_eq_cartanRootCharacter_smul hh hα g hx⟩
  have hd (i) : D (B.b i) ∈ Wt B.b (w) ((w) i) := by
    obtain ⟨c, hc⟩ := hscalar i
    rw [hc _ (B.mem i)]
    exact Submodule.smul_mem _ _ (basis_mem_supp B.b rfl)
  have hu : IsUpper B.b w D := fun i => wt_le_fge (hd i)
  have hgr : gr B.b (w) D = D := by
    apply B.b.ext
    intro i
    rw [gr_basis, projEq_eq_self B.b (w) (hd i)]
  have hc : gr B.b (w) p.val * D = D * gr B.b (w) p.val := by
    apply B.b.ext
    intro i
    obtain ⟨c, hci⟩ := hscalar i
    rw [Module.End.mul_apply, Module.End.mul_apply, hci _ (B.mem i), map_smul,
      hci _ (B.gr_preserves_label f hf p.val i)]
  have ht : IsUpper B.b w T := (hp.mul hu).mul hp.inv
  have he : gr B.b w T = D := by
    dsimp only [T]
    rw [gr_mul (hp.mul hu) hp.inv, gr_mul hp hu, hgr, hc, mul_assoc,
      (gr_mul_gr_inv hp).1, mul_one]
  refine ⟨(B.graded_fixed_iff f T ht).mpr ?_, ht, he⟩
  rw [he]
  exact fun _ hy => complexAdjoint_eq_self_of_mem_zeroRootSpace hh.1 g hy

end RealReductiveGroup.CartanRootFrame

/-- Test triangularity by comparing the lowest weights of transformed root vectors. -/
theorem cartanTriangularity {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CartanTriangularityStatement R := by
  intro h hh B f
  refine ⟨fun T hl ht => ?_, B.diagonal_conjugate f hh⟩
  have hu := B.upper_of_test f hh T hl ht
  exact ⟨hu, B.graded_root f hh T hl ht, (B.graded_fixed_iff f T hu).mp ht⟩

end Langlands.RealReductive
