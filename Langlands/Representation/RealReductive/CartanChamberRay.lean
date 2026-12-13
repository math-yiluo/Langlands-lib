import Langlands.Representation.RealReductive.FixedRealCartanRoot
import Langlands.Representation.RealReductive.RealCartanChamberEstimate
import Langlands.Representation.RealReductive.CartanSliceNormalizedNumerator
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.InvariantIntegralWallChart

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
open Filter _root_.Topology
variable {R} {α : 𝔱 →ₗ[ℝ] ℂ}

/-- Root criterion for a Cartan translate of a slice, using the discriminant
product for an arbitrary positive system. -/
theorem isRegular_mul_cartanSlice_iff (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (k : R.cartanSubgroup 𝔱) (x : 𝔱) :
    R.IsRegular (((k : R.zeroGroup) : G) * R.cartanSlice 𝔱 x) ↔
      ∀ α, R.IsCartanRoot 𝔱 α → (R.cartanRootCharacter 𝔱 α k : ℂ) * Complex.exp (α x) ≠ 1 := by
  have hm : (x : R.lieAlgebra) ∈ R.lieZeroGroup :=
    (R.mem_lieZeroGroup_iff_exp _).mpr (by rw [h₀]; trivial)
  let y := cartanExponential ht (Multiplicative.ofAdd ⟨x, x.property, hm⟩)
  have he (β) (hb : R.IsCartanRoot 𝔱 β) : (R.cartanRootCharacter 𝔱 β (k*y) : ℂ) =
      (R.cartanRootCharacter 𝔱 β k : ℂ) * Complex.exp (β x) := by
    rw [map_mul, Units.val_mul, cartanRootCharacter_eq_exp_of_coe_eq_exp ht hb x y rfl]
  obtain ⟨p, hp⟩ := exists_isCartanPositiveSystem ht
  change R.IsRegular (((k*y : R.cartanSubgroup 𝔱) : R.zeroGroup) : G) ↔ _
  rw [IsRegular, ← Complex.ofReal_ne_zero, weylDiscriminant_eq_rootProduct ht hp,
    Finset.prod_ne_zero_iff]
  constructor
  · intro h β hb
    rw [← he β hb]
    rcases (hp.1 β).mp hb with hm | hm
    · exact (sub_ne_zero.mp (mul_ne_zero_iff.mp (h β hm)).1).symm
    · have hne := (sub_ne_zero.mp (mul_ne_zero_iff.mp (h (-β) hm)).2).symm
      rwa [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan ht),
        Units.val_inv_eq_inv_val, inv_inv] at hne
  · intro h β hb
    have hβ := (hp.1 β).mpr (Or.inl hb)
    rw [he β hβ, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero, ne_comm, ne_comm (a := (1 : ℂ)),
      inv_ne_one]
    exact ⟨h β hβ, h β hβ⟩

variable {k : R.cartanSubgroup 𝔱} {d Y : ↥(𝔱.toSubmodule ⊓ R.pSpace)}

theorem IsFixedRealRoot.split_ne_zero (ha : R.IsFixedRealRoot k α)
    (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hg : R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val)) :
    R.cartanSplitRoot 𝔱 α d ≠ 0 := by
  intro he
  have hz : α (R.splitCartanInclusion 𝔱 d) = 0 := Complex.ext he (ha.1.2 _)
  have hn := (isRegular_mul_cartanSlice_iff h₀ ht k (R.splitCartanInclusion 𝔱 d)).mp hg α ha.1.1
  simp [ha.2, hz] at hn

private theorem phase_eq_one {z y : ℂ} (hz : ‖z‖ = 1) (he : z * Complex.exp y = 1) :
    z * Complex.exp ((y.im : ℂ) * Complex.I) = 1 := by
  have hn := congrArg norm he
  rw [norm_mul, hz, one_mul, norm_one, Complex.norm_exp, Real.exp_eq_one_iff] at hn
  have hy : (y.im : ℂ) * Complex.I = y := by simpa [hn] using Complex.re_add_im y
  rwa [hy]

/-- A displacement with no new phase cancellations and preserving the
strict inequalities of all fixed positive real roots. -/
def IsChamberBasePoint (k : R.cartanSubgroup 𝔱) (d : ↥S) (x : 𝔱) : Prop :=
  ∀ α, R.IsCartanRoot 𝔱 α →
    (¬ R.IsFixedRealRoot k α → (R.cartanRootCharacter 𝔱 α k : ℂ) *
      Complex.exp (((α x).im : ℂ) * Complex.I) ≠ 1) ∧
    (R.IsFixedRealRoot k α → 0 < R.cartanSplitRoot 𝔱 α d →
      0 < R.cartanSplitRoot 𝔱 α d + (α x).re)

private theorem phase_continuous (z : ℂ) (α : 𝔱 →ₗ[ℝ] ℂ) :
    Continuous (fun x => z * Complex.exp (((α x).im : ℂ) * Complex.I)) := by
  have h := α.continuous_of_finiteDimensional
  fun_prop

theorem isOpen_chamberBasePoint (ht : R.IsThetaStableCartan 𝔱) (k : R.cartanSubgroup 𝔱) (d : ↥S) :
    IsOpen {x | R.IsChamberBasePoint k d x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change R.IsChamberBasePoint k d x at hx
  change ∀ᶠ y in 𝓝 x, R.IsChamberBasePoint k d y
  unfold IsChamberBasePoint
  refine (finite_cartanRoots ht.1).eventually_all.mpr ?_
  intro β hb
  rw [eventually_and]
  constructor
  · by_cases hf : R.IsFixedRealRoot k β
    · exact Eventually.of_forall fun _ h => (h hf).elim
    exact ((phase_continuous (R.cartanRootCharacter 𝔱 β k : ℂ) β).continuousAt.eventually_ne
      ((hx β hb).1 hf)).mono fun _ he _ => he
  · by_cases hf : R.IsFixedRealRoot k β ∧ 0 < R.cartanSplitRoot 𝔱 β d
    · have h : Continuous (fun y => R.cartanSplitRoot 𝔱 β d + (β y).re) :=
        continuous_const.add (Complex.continuous_re.comp β.continuous_of_finiteDimensional)
      exact (h.continuousAt.eventually (lt_mem_nhds ((hx β hb).2 hf.1 hf.2))).mono fun _ he _ _ => he
    exact Eventually.of_forall fun _ ha hp => (hf ⟨ha,hp⟩).elim

private theorem exists_phase_direction (ht : R.IsThetaStableCartan 𝔱) :
    ∃ Z : 𝔱, ∀ β, R.IsCartanRoot 𝔱 β → ¬ R.IsRealCartanRoot 𝔱 β → (β Z).im ≠ 0 := by
  let J := {β : 𝔱 →ₗ[ℝ] ℂ | R.IsCartanRoot 𝔱 β ∧ ¬ R.IsRealCartanRoot 𝔱 β}
  let : Finite J := ((finite_cartanRoots ht.1).subset (fun _ h => h.1) : J.Finite).to_subtype
  let f (β : J) := Complex.imLm.comp β.val
  have hne (β : J) : ∃ Z ∈ (⊤ : Submodule ℝ 𝔱), f β Z ≠ 0 := by
    by_contra! h
    exact β.property.2 ⟨β.property.1, fun Z => h Z trivial⟩
  obtain ⟨Z, _, hz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists ⊤ f hne
  exact ⟨Z, fun β hb hn => hz ⟨β, hb, hn⟩⟩

private theorem eventually_chamberBasePoint (ht : R.IsThetaStableCartan 𝔱)
    (k : R.cartanSubgroup 𝔱) (d : ↥S) :
    ∃ Z : 𝔱, ∀ᶠ t : ℝ in 𝓝[>] 0, R.IsChamberBasePoint k d (t • Z) := by
  obtain ⟨Z, hz⟩ := exists_phase_direction ht
  refine ⟨Z, ?_⟩
  have hZ : Tendsto (fun t : ℝ => t • Z) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := Z))).continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  unfold IsChamberBasePoint
  refine (finite_cartanRoots ht.1).eventually_all.mpr ?_
  intro β hb
  have hβ := β.continuous_of_finiteDimensional
  rw [eventually_and]
  constructor
  · by_cases he : R.cartanRootCharacter 𝔱 β k = 1
    · have h : Continuous (fun x => ‖((β x).im : ℂ) * Complex.I‖) := by fun_prop
      have hs := hZ.eventually (h.continuousAt.eventually (gt_mem_nhds
        (show ‖((β 0).im : ℂ) * Complex.I‖ < 2 * Real.pi by simp [Real.pi_pos])))
      filter_upwards [hs, self_mem_nhdsWithin] with t ht ht' hf hq
      rw [he, Units.val_one, one_mul] at hq
      have hzero := eq_zero_of_exp_eq_one_of_norm_lt ht hq
      have hnr : ¬ R.IsRealCartanRoot 𝔱 β := fun h => hf ⟨h, he⟩
      rw [map_smul, Complex.smul_im, smul_eq_mul] at hzero
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (ne_of_gt ht') (hz β hb hnr)))
        Complex.I_ne_zero hzero
    have hn : (R.cartanRootCharacter 𝔱 β k : ℂ) * Complex.exp (((β 0).im : ℂ) * Complex.I) ≠ 1 := by
      simpa using (show (R.cartanRootCharacter 𝔱 β k : ℂ) ≠ 1 from fun e => he (Units.ext e))
    exact (hZ.eventually ((phase_continuous _ β).continuousAt.eventually_ne hn)).mono fun _ h _ => h
  · by_cases hp : 0 < R.cartanSplitRoot 𝔱 β d
    · have h : Continuous (fun y => R.cartanSplitRoot 𝔱 β d + (β y).re) := continuous_const.add (Complex.continuous_re.comp hβ)
      exact (hZ.eventually (h.continuousAt.eventually (lt_mem_nhds
        (show 0 < R.cartanSplitRoot 𝔱 β d + (β 0).re by simpa)))).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ _ h => (hp h).elim

local notation "L" => R.splitCartanInclusion 𝔱

private theorem fixed_sign (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hg : R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val))
    (hy : ∀ β, R.IsFixedRealRoot k β → 0 < R.cartanSplitRoot 𝔱 β d → 0 ≤ R.cartanSplitRoot 𝔱 β Y)
    {x : 𝔱} (hx : R.IsChamberBasePoint k d x) {t : ℝ} (ht' : 0 ≤ t)
    (ha : R.IsFixedRealRoot k α) : (α (L d + (x + t • L Y))).re ≠ 0 := by
  have hpos (β) (hb : R.IsFixedRealRoot k β) (hp : 0 < R.cartanSplitRoot 𝔱 β d) :
      0 < (β (L d + (x + t • L Y))).re := by
    rw [map_add, map_add, map_smul, Complex.add_re, Complex.add_re, Complex.smul_re,
      smul_eq_mul, ← add_assoc]
    exact add_pos_of_pos_of_nonneg ((hx β hb.1.1).2 hb hp) (mul_nonneg ht' (hy β hb hp))
  rcases (ha.split_ne_zero h₀ ht hg).lt_or_gt with h | h
  · have hn := hpos (-α) (ha.neg ht) (by
      rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re]
      exact neg_pos.mpr h)
    rw [LinearMap.neg_apply, Complex.neg_re, neg_pos] at hn
    exact hn.ne
  exact (hpos α ha h).ne'

theorem IsChamberBasePoint.regular (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hk : ((k : R.zeroGroup) : G) ∈ R.maximalCompact)
    (hg : R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val))
    (hy : ∀ β, R.IsFixedRealRoot k β → 0 < R.cartanSplitRoot 𝔱 β d → 0 ≤ R.cartanSplitRoot 𝔱 β Y)
    {x : 𝔱} (hx : R.IsChamberBasePoint k d x) {t : ℝ} (ht' : 0 ≤ t) :
    R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val * R.cartanSlice 𝔱 (x + t • L Y)) := by
  rw [mul_assoc, show R.exp d.val = R.cartanSlice 𝔱 (L d) from rfl, ← R.cartanSlice_add 𝔱 ht.1,
    isRegular_mul_cartanSlice_iff h₀ ht]
  intro β hb he
  by_cases hf : R.IsFixedRealRoot k β
  · rw [hf.2, Units.val_one, one_mul] at he
    have hn := congrArg norm he
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at hn
    exact fixed_sign h₀ ht hg hy hx ht' hf hn
  have hn : ‖(R.cartanRootCharacter 𝔱 β k : ℂ)‖ = 1 :=
    R.norm_cartanRootCharacter_compactPart β ⟨k, k.property, hk⟩
  have he' := phase_eq_one hn he
  rw [map_add, map_add, map_smul, Complex.add_im, Complex.add_im, Complex.smul_im,
    cartanRoot_im_eq_zero_of_mem_pSpace ht hb (L d) d.property.2,
    cartanRoot_im_eq_zero_of_mem_pSpace ht hb (L Y) Y.property.2, smul_zero, add_zero, zero_add] at he'
  exact (hx β hb).1 hf he'

/-- Arbitrarily small open sets of base points for regular forward rays. -/
theorem exists_regular_chamberRay (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hk : ((k : R.zeroGroup) : G) ∈ R.maximalCompact)
    (hg : R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val))
    (hy : ∀ β, R.IsFixedRealRoot k β → 0 < R.cartanSplitRoot 𝔱 β d → 0 ≤ R.cartanSplitRoot 𝔱 β Y)
    {V : Set 𝔱} (hV : V ∈ 𝓝 0) :
    ∃ U : Set 𝔱, U ⊆ V ∧ IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t →
      R.IsRegular (((k : R.zeroGroup) : G) * R.exp d.val * R.cartanSlice 𝔱 (x + t • L Y)) := by
  obtain ⟨Z, hz⟩ := eventually_chamberBasePoint ht k d
  have hZ : Tendsto (fun t : ℝ => t • Z) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := Z))).continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  obtain ⟨t, htv, htZ⟩ := ((hZ.eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr hV))).and hz).exists
  refine ⟨interior V ∩ {x | R.IsChamberBasePoint k d x}, Set.inter_subset_left.trans interior_subset,
    isOpen_interior.inter (isOpen_chamberBasePoint ht k d), ⟨_, htv, htZ⟩, ?_⟩
  exact fun _ hx _ ht' => IsChamberBasePoint.regular h₀ ht hk hg hy hx.2 ht'

end Langlands.RealReductive.RealReductiveGroup
