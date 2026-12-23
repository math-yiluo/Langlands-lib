import Langlands.Endoscopy.Real.ProductRealRootMove
import Langlands.Representation.RealReductive.CompactCartanRootOperators
import Langlands.Representation.RealReductive.CompactCartanWallShift

/-! # Type D parity under the complex reflection group and real normalizers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical ContDiff Manifold

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
open RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean
  Langlands.Algebra.HarishChandra Langlands.LinearLieGroup
open private RealReductiveGroup.exists_root_of_reflectionRoot RealReductiveGroup.reflectionRoot_coroot
  from Langlands.Representation.RealReductive.CompactCartanRegularOrbit
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {k : s.I → ℕ} {F : Frame R 𝔥 P s}
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht

include hc ht in
theorem form_imaginary (F : Frame R 𝔥 P s) (j : Index s) (X : 𝔥) : (F.form j X).re = 0 := by
  have hs : Function.Surjective (R.cartanZeroToCartan 𝔥) :=
    fun _ => exists_cartanZeroToCartan_eq (fun _ =>
      R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
        (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) (R.exp_mem_connectedComponent_one _))
  obtain ⟨Y,rfl⟩ := hs X
  let t : R.cartanSubgroup 𝔥 := ⟨_,cartanZeroExp_mem_cartanSubgroup ht.1 Y⟩
  have hn : ‖(F.coord j t : ℂ)‖ = 1 := Circle.norm_coe (F.toTorus hc ht t j)
  rwa [F.exponential j Y t rfl, Complex.norm_exp, Real.exp_eq_one_iff] at hn

include hc ht in
theorem weightForm_imaginary (F : Frame R 𝔥 P s) (e : Index s → ℤ) (X : 𝔥) :
    (F.weightForm e X).re = 0 := by
  simp [weightForm, LinearMap.sum_apply, Complex.re_sum, F.form_imaginary hc ht]

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "H" => R.cartanSliceSubalgebra 𝔥
local notation "W" => rootReflectionGroup H
local notation "L" => R.cartanSliceForm 𝔥

/-- The complex Weyl element preserves each parity class of the chamber on the slice. -/
def PreservesParity (F : Frame R 𝔥 P s) (C : Chamber s k) (w : W) : Prop :=
  ∀ v : Move s, ∃ u : ParityMoves v, w.val (L (F.weightForm (C.exponent v))) =
    L (F.weightForm (C.exponent u.val))

variable {C : Chamber s k}

theorem PreservesParity.mul {w z : W} (hw : F.PreservesParity C w) (hz : F.PreservesParity C z) :
    F.PreservesParity C (w * z) := by
  intro v
  obtain ⟨b,hb⟩ := hz v
  obtain ⟨a,ha⟩ := hw b.val
  refine ⟨⟨a.val,b.property.trans a.property⟩,?_⟩
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,hb]
  exact ha

include ht in
theorem slice_reflection (i : ReflectionRoot H) {ν : 𝔥 →ₗ[ℝ] ℂ} (hν : ∀ X : 𝔥, (ν X).re = 0) :
    ∃ α, R.IsRoot 𝔥 α ∧ i.reflection.val (L ν) = L (R.compactCartanReflectWeight α ν) := by
  obtain ⟨α,hα,hi⟩ := RealReductiveGroup.exists_root_of_reflectionRoot R i
  refine ⟨α,hα,?_⟩
  have he : L ν i.coroot = (R.compactCartanCorootEvaluation α ν : ℂ) := by
    rw [RealReductiveGroup.reflectionRoot_coroot R ht i hα hi, map_smul, R.cartanSliceForm_apply_transport,
      ← R.compactCartanForm_corootElement ht hα hν, compactCartanCorootElement, map_smul]
  rw [ReflectionRoot.reflection_apply, he, hi, R.compactCartanReflectWeight_apply]
  let T := (R.cartanSliceFormEquiv 𝔥).toLinearMap.restrictScalars ℝ
  change T ν - (R.compactCartanCorootEvaluation α ν : ℂ) • T α =
    T (ν - R.compactCartanCorootEvaluation α ν • α)
  rw [map_sub, map_smul, Complex.coe_smul]

include hc ht hP in
theorem preservesParity_reflection (hF : F.StandardCoroots) (hn : s.NO % 2 = 0)
    (C : Chamber s k) (i : ReflectionRoot H) : F.PreservesParity C i.reflection := by
  intro v
  obtain ⟨α,hα,hi⟩ := slice_reflection ht i (F.weightForm_imaginary hc ht (C.exponent v))
  obtain ⟨u,hu⟩ := exists_move_reflect ht hP hF hn C v hα
  exact ⟨u,hi.trans (congrArg (R.cartanSliceForm 𝔥) hu)⟩

include hc ht hP in
theorem preservesParity (hF : F.StandardCoroots) (hn : s.NO % 2 = 0)
    (C : Chamber s k) (w : W) : F.PreservesParity C w := by
  have hmem : w ∈ Subgroup.closure (Set.range (ReflectionRoot.reflection : ReflectionRoot H → W)) := by
    rw [ReflectionRoot.closure_range]
    exact Subgroup.mem_top _
  suffices F.PreservesParity C w ∧ F.PreservesParity C w⁻¹ from this.1
  induction hmem using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    have hi := preservesParity_reflection hc ht hP hF hn C i
    rw [inv_eq_of_mul_eq_one_right i.reflection_mul_self]
    exact ⟨hi,hi⟩
  | one =>
    have h : F.PreservesParity C 1 := fun v => ⟨⟨v,rfl⟩,rfl⟩
    rw [inv_one]
    exact ⟨h,h⟩
  | mul a b _ _ ha hb =>
    rw [mul_inv_rev]
    exact ⟨ha.1.mul hb.1,hb.2.mul ha.2⟩
  | inv a _ ha =>
    rw [inv_inv]
    exact ⟨ha.2,ha.1⟩

include hc ht in
theorem exists_slice_action (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (ν : 𝔥 →ₗ[ℝ] ℂ) : ∃ w : W, w.val (L ν) = L (R.normalizerTransport hI hh n ν) := by
  have hg := conjSubalgebra_eq_of_mem_normalizer hI hh n.property
  have he : R.normalizerTransport hI hh n ν = R.cartanConjForms hg ν := by
    ext1 X
    exact congrArg ν (Subtype.ext (R.coe_cartanConjLieEquiv_symm hg X).symm)
  rw [he]
  obtain ⟨X,hX,_⟩ := R.exists_isDominant_positiveRootsOf ht ν
  have hΔ : R.IsPositiveSystem 𝔥 (R.positiveRootsOf 𝔥 X) := ⟨X,hX,rfl⟩
  apply (R.cartanSliceParameterCharacter_eq_iff ht.1 (L ν) (L (R.cartanConjForms hg ν))).mp
  rw [R.cartanSliceParameterCharacter_compact ht hΔ,
    R.cartanSliceParameterCharacter_compact ht hΔ,
    R.compactCartanCentralCharacter_cartanConjForms hI ht hΔ hg]

include hP in
theorem normalizerTransport_exponent (hind : LinearIndependent ℝ F.form) (hn : s.NO % 2 = 0)
    (C : Chamber s k) (v : Move s)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    ∃ u : ParityMoves v, R.normalizerTransport hI hh n (F.weightForm (C.exponent v)) =
      F.weightForm (C.exponent u.val) := by
  obtain ⟨w,hw⟩ := exists_slice_action hc ht n (F.weightForm (C.exponent v))
  obtain ⟨u,hu⟩ := preservesParity hc ht hP (F.standardCoroots hI ht hP hind) hn C w v
  exact ⟨u,(R.cartanSliceFormEquiv 𝔥).injective (hw.symm.trans hu)⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
