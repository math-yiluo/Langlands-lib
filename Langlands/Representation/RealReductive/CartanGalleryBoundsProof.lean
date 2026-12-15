import Langlands.Representation.RealReductive.CartanGalleryBoundsStatement
import Langlands.Representation.RealReductive.AdjointEndExp
import Langlands.Geometry.Manifold.LinearLieGroup.Exponential

open Module Langlands.RealReductive.AdjointEnd
open scoped Pointwise
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
    {B : R.CartanRootFrame h} {f : Dual ℝ (h →ₗ[ℝ] ℂ)} (W : B.Gallery f)

local notation "L" => R.complexLieAlgebra
local notation "E" => Module.End ℂ L

private theorem multiplier_cont (i : Fin W.n) (r : Bool) :
    Continuous ((W.triple i).multiplier r) := by
  have he : Continuous (fun t : ℂ => expAd L (t • B.b (W.order i).val)) := by
    simp only [expAd_eq,map_smul]
    exact (Langlands.LinearLieGroup.contDiff_exp E (n := 1)).continuous.comp
      (continuous_id.smul continuous_const)
  cases r with
  | false => exact he.comp continuous_neg
  | true => exact he.mul continuous_const

private theorem prefix_compact (j : ℕ) (hj : j ≤ W.n) :
    ∃ S : Set E, IsCompact S ∧ ∀ (T : E) (D : W.Run T), ∀ l ≤ j, ∃ H ∈ S, D.op l = H * T := by
  induction j with
  | zero =>
    refine ⟨{1},isCompact_singleton,?_⟩
    intro T D l hl
    rw [Nat.eq_zero_of_le_zero hl]
    exact ⟨1,rfl,by rw [D.start,one_mul]⟩
  | succ j ih =>
    let i : Fin W.n := ⟨j,hj⟩
    obtain ⟨S,hS,hs⟩ := ih (by omega)
    let U := ⋃ r : Bool, (W.triple i).multiplier r '' Metric.closedBall (0 : ℂ) 1
    have hU : IsCompact U := isCompact_iUnion fun r =>
      (isCompact_closedBall _ _).image (multiplier_cont W i r)
    refine ⟨S ∪ (U * S),hS.union (hU.mul hS),?_⟩
    intro T D l hl
    by_cases hlj : l ≤ j
    · obtain ⟨H,hH,h⟩ := hs T D l hlj
      exact ⟨H,Or.inl hH,h⟩
    obtain ⟨H,hH,h⟩ := hs T D j le_rfl
    have hm : (W.triple i).multiplier (D.branch i) (D.arg i) ∈ U :=
      Set.mem_iUnion.mpr ⟨_,D.arg i,by simpa using D.bounded i,rfl⟩
    refine ⟨_,Or.inr (Set.mul_mem_mul hm hH),?_⟩
    rw [show l = i.val + 1 by dsimp [i]; omega,D.step,mul_assoc]
    exact congrArg (_ * ·) h

private theorem norm_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (p : X →ₗ[ℂ] ℂ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x, ‖p x‖ ≤ b * ‖x‖ :=
  ⟨‖p.toContinuousLinearMap‖,norm_nonneg _,p.toContinuousLinearMap.le_opNorm⟩

set_option maxHeartbeats 800000 in
theorem cartanGalleryBounds (R : RealReductiveGroup A G) : CartanGalleryBoundsStatement R := by
  intro h B f W M
  obtain ⟨S,hS,hs⟩ := prefix_compact W W.n le_rfl
  obtain ⟨a,ha⟩ := hS.exists_bound_of_continuousOn continuousOn_id
  let p : Fin W.n → M →ₗ[ℂ] ℂ := fun i : Fin W.n => (B.b.coord (W.order i).val).comp
    (LinearMap.applyₗ (R := ℂ) (W.triple i).H : M →ₗ[ℂ] R.complexLieAlgebra)
  choose b hb hb' using fun i => norm_bound (X := M) (p i)
  let c := fun i : Fin W.n => ‖B.b.repr (W.triple i).H (W.order i).val‖
  let C := fun i => b i * |a| + c i
  have hc (i) : 0 ≤ C i := by exact add_nonneg (mul_nonneg (hb i) (abs_nonneg _)) (norm_nonneg _)
  refine ⟨S,1 + ∑ i, C i,hS,by exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hc i),?_⟩
  intro T D
  refine ⟨hs T D,?_⟩
  intro i
  obtain ⟨H,hH,hHT⟩ := hs T D i.val i.isLt.le
  have hle : C i ≤ 1 + ∑ j, C j := (Finset.single_le_sum (f := C) (fun j _ => hc j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hlin : ‖p i (H * T)‖ ≤ b i * (|a| * ‖T‖) := by
    refine (hb' i _).trans ?_
    exact mul_le_mul_of_nonneg_left ((norm_mul_le H T).trans
      (mul_le_mul_of_nonneg_right ((ha H hH).trans (le_abs_self _)) (norm_nonneg _))) (hb i)
  rw [D.read_param,RealReductiveGroup.CartanRootFrame.RootTriple.parameter,hHT,norm_div,norm_neg,
    Complex.norm_ofNat,map_sub,Finsupp.sub_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + ‖T‖))
  have hsub := norm_sub_le (p i (H * T)) (B.b.repr (W.triple i).H (W.order i).val)
  change ‖p i (H * T) - B.b.repr (W.triple i).H (W.order i).val‖ / 2 ≤ _
  have hh : 0 ≤ b i * |a| := mul_nonneg (hb i) (abs_nonneg _)
  have hcc : 0 ≤ c i := norm_nonneg _
  change _ ≤ (b i * |a| + c i) * (1 + ‖T‖)
  change _ ≤ _ + c i at hsub
  nlinarith [norm_nonneg (p i (H * T)), mul_nonneg hcc (norm_nonneg T)]

end Langlands.RealReductive
