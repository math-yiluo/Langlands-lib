import Langlands.Representation.RealReductive.RealCartanChamberEstimate
import Langlands.Representation.RealReductive.RealCartanWallOrbit
import Langlands.Representation.RealReductive.RealCartanRootReflection

/-! # Split rates of singular Cartan expansions -/
noncomputable section
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Filter
open scoped Classical ContDiff Manifold TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "S" => (h.toSubmodule ⊓ R.pSpace)
local notation "D" => (H →ₗ[ℂ] ℂ)
variable {ι : Type i} {α : ι → h →ₗ[ℝ] ℂ} {P : ∀ i, R.RealCartanRootTriple h (α i)}

open private lieAlgebraTraceForm_adjoint lieAlgebraTraceForm_symmetric from
  Langlands.Representation.RealReductive.CartanWeylDenominator
open private adjoint_reflectionRepresentative_coroot from
  Langlands.Representation.RealReductive.RealCartanRootReflection

private theorem trace_pos_split (X : ↥S) (hx : X ≠ 0) : 0 < R.lieAlgebraTraceForm X X := by
  have he : R.daggerLie X = X := Subtype.ext (R.mem_pSpace.mp X.property.2)
  simpa only [he] using R.lieAlgebraTraceForm_daggerLie_pos
    (show (X : R.lieAlgebra) ≠ 0 from fun e => hx (Subtype.ext e))

private theorem split_trace_dual (L : Module.Dual ℝ ↥S) :
    ∃ X : ↥S, ∀ Y : ↥S, R.lieAlgebraTraceForm X Y = L Y := by
  let B := R.lieAlgebraTraceForm.restrict S
  have left (X : ↥S) (hx : ∀ Y : ↥S, B X Y = 0) : X = 0 := by
    by_contra hn
    exact (trace_pos_split X hn).ne' (hx X)
  have hn : B.Nondegenerate := by
    refine ⟨left, fun X hx => left X fun Y => ?_⟩
    change R.lieAlgebraTraceForm X Y = 0
    rw [lieAlgebraTraceForm_symmetric R]
    exact hx Y
  exact ⟨(B.toDual hn).symm L, fun Y => LinearMap.congr_fun ((B.toDual hn).apply_symm_apply L) Y⟩

private theorem split_trace_normal {β : h →ₗ[ℝ] ℂ} (Q : R.RealCartanRootTriple h β)
    (X : ↥S) : R.lieAlgebraTraceForm X Q.splitNormal =
      R.cartanSplitRoot h β X * R.lieAlgebraTraceForm Q.splitNormal Q.splitNormal := by
  let Y : h := ⟨X.val,X.property.1⟩
  let Z : R.lieAlgebra := Q.coroot
  have he := lieAlgebraTraceForm_adjoint R Q.reflectionRepresentative Y Z
  rw [Q.adjoint_reflectionRepresentative Y, show R.adjoint Q.reflectionRepresentative Z = -Z from
    adjoint_reflectionRepresentative_coroot Q, map_neg, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at he
  change R.lieAlgebraTraceForm Y ((2 : ℝ)⁻¹ • Z) = (β Y).re *
    R.lieAlgebraTraceForm ((2 : ℝ)⁻¹ • Z) ((2 : ℝ)⁻¹ • Z)
  rw [map_smul, map_smul, map_smul, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  unfold Z at *
  linarith

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

/-- Coefficient of a distinct exponent, summing over the stabilizer ambiguity. -/
def cartanOrbitCoefficient [Fintype W] (ν : D) (c : W → ℂ) (μ : D) : ℂ :=
  ∑ w ∈ Finset.univ.filter (fun w : W => w.val ν = μ), c w

private theorem sum_range_mul {J V : Type*} [Fintype J] (g : J → V) (a : J → ℂ) (f : V → ℂ) :
    ∑ μ : Set.range g, (∑ j ∈ Finset.univ.filter (fun j => g j = μ.val), a j) * f μ =
      ∑ j, a j * f (g j) := by
  let q : J → Set.range g := fun j => ⟨g j,j,rfl⟩
  rw [← Finset.sum_fiberwise Finset.univ q (fun j => a j * f (g j))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul]
  have he (j : J) : q j = μ ↔ g j = μ.val := Subtype.ext_iff
  simp only [he]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

theorem sum_cartanOrbitCoefficient [Fintype W] (ν : D) (c : W → ℂ) (f : D → ℂ) :
    ∑ μ : Set.range (fun w : W => w.val ν), cartanOrbitCoefficient (R := R) (h := h) ν c μ * f μ =
      ∑ w : W, c w * f (w.val ν) :=
  sum_range_mul (fun w : W => w.val ν) c f

theorem HasChamberRayGrowth.orbit_nonpos [Fintype W] (ν : D) (c : W → ℂ) (hg : R.HasChamberRayGrowth α ν c)
    {μ : D} (hμ : μ ∈ (Set.range (fun w : W => w.val ν))) (hc : cartanOrbitCoefficient (R := R) (h := h) ν c μ ≠ 0)
    (Y : ↥S) (hy : ∀ i, 0 ≤ R.cartanSplitRoot h (α i) Y) : R.sliceSplitRate μ Y ≤ 0 := by
  obtain ⟨U,hu,hne,hg'⟩ := hg Y hy
  let Λ := fun m : ↥(Set.range (fun w : W => w.val ν)) => R.cartanSliceRestrictForm h m.val
  have hi : Function.Injective Λ := fun _ _ he => Subtype.ext (cartanSliceRestrictForm_injective (R := R) (𝔱 := h) he)
  refine cartanRate_nonpos_of_ray_growth Λ hi (fun m => cartanOrbitCoefficient (R := R) (h := h) ν c m) hu hne
    (R.splitCartanInclusion h Y) ?_ ⟨μ,hμ⟩ hc
  intro x hx
  obtain ⟨C,n,hb⟩ := hg' x hx
  refine ⟨C,n,?_⟩
  filter_upwards [hb] with t ht
  rw [sum_cartanOrbitCoefficient (R := R) (h := h) ν c (fun m => Complex.exp
    (R.cartanSliceRestrictForm h m (x + t • R.splitCartanInclusion h Y)))]
  exact ht


private theorem exists_second_of_vanishing {J V : Type*} [Fintype J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : J → V →ₗ[ℝ] ℂ) (a : J → ℂ)
    (he : ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, schmidCartanWallExpansion L a x = 0)
    (j : J) (hj : a j ≠ 0) : ∃ k, k ≠ j ∧ L k = L j ∧ a k ≠ 0 := by
  obtain ⟨U,hu,hne,he⟩ := he
  have hs := schmidCartanWallExpansion_fiber_sum_eq_of_eqOn L a (fun _ => 0) hu hne
    (fun x hx => by simpa [schmidCartanWallExpansion] using he x hx) j
  rw [Finset.sum_const_zero] at hs
  by_contra! hn
  apply hj
  rw [Finset.sum_eq_single j] at hs
  · exact hs
  · exact fun k hk hkj => hn k hkj (Finset.mem_filter.mp hk).2
  · simp

namespace RealCartanRootTriple
open private wallReflectionRoot_kernel from Langlands.Representation.RealReductive.RealCartanWallOrbit
variable {β : h →ₗ[ℝ] ℂ} (Q : R.RealCartanRootTriple h β)
local notation "C(" x ")" => R.cartanSliceEquiv h ((1 : ℂ) ⊗ₜ[ℝ] x)

include Q in
private theorem rate_other (hh : R.IsThetaStableCartan h) (hβ : R.IsRealCartanRoot h β)
    (ν : D) {μ η : D} (hμ : μ ∈ Set.range fun w : W => w.val ν)
    (hη : η ∈ Set.range fun w : W => w.val ν) (hn : η ≠ μ)
    (he : R.sliceWallWeight β η = R.sliceWallWeight β μ) (X : ↥S) :
    R.sliceSplitRate η X = R.sliceSplitRate μ X -
      2 * R.cartanSplitRoot h β X * R.sliceSplitRate μ Q.splitNormal := by
  let i := Q.wallReflectionRoot hβ
  let a := (η i.coroot - μ i.coroot) / 2
  have hl : η = μ + a • i.root := by
    apply cartanSliceRestrictForm_injective (R := R) (𝔱 := h)
    ext x : 1
    obtain ⟨⟨z,t⟩,rfl⟩ := Q.splitWallChart.surjective x
    have hz : η C(z.val) = μ C(z.val) := LinearMap.congr_fun he z
    have hr : i.root C(z.val) = 0 := wallReflectionRoot_kernel Q hβ z
    have ht : C(Q.splitWallChart (z,t)) = C(z.val) + (t : ℂ) • i.coroot := by
      change C(z.val + t • Q.coroot) = C(z.val) + (t : ℂ) • C(Q.coroot)
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, ← map_smul]
      rfl
    change η C(Q.splitWallChart (z,t)) = (μ + a • i.root) C(Q.splitWallChart (z,t))
    simp only [ht,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hr,hz,i.two,
      smul_eq_mul,a]
    ring
  obtain ⟨j,hj⟩ := hμ
  obtain ⟨k,hk⟩ := hη
  have he' : (k * j⁻¹).val μ = η := by
    rw [← hj, ← hk]
    change ((k * j⁻¹) * j).val ν = k.val ν
    rw [inv_mul_cancel_right]
  have hor := i.eq_or_reflection_of_smul (R.isSplitCartan_cartanSliceSubalgebra h hh.1)
    μ (k * j⁻¹) a (he'.trans hl)
  rw [he'] at hor
  rw [hor.resolve_left hn, ReflectionRoot.reflection_apply]
  exact Q.sliceSplitRate_reflection hβ μ X

private theorem exists_other_rate [Fintype W] (hh : R.IsThetaStableCartan h)
    (hβ : R.IsRealCartanRoot h β) (ν : D) (c : W → ℂ)
    (hv : ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, R.sliceWallDerivative Q ν c x = 0)
    {μ : D} (hμ : μ ∈ Set.range fun w : W => w.val ν)
    (hc : cartanOrbitCoefficient (R := R) (h := h) ν c μ ≠ 0)
    (hn : R.sliceSplitRate μ Q.splitNormal ≠ 0) :
    ∃ η ∈ Set.range (fun w : W => w.val ν), cartanOrbitCoefficient (R := R) (h := h) ν c η ≠ 0 ∧
      R.sliceSplitRate η Q.splitNormal ≠ 0 ∧ ∀ X : ↥S, R.sliceSplitRate η X =
        R.sliceSplitRate μ X - 2 * R.cartanSplitRoot h β X * R.sliceSplitRate μ Q.splitNormal := by
  let J := Set.range fun w : W => w.val ν
  let L := fun m : J => R.sliceWallWeight β m.val
  let a := fun m : J => cartanOrbitCoefficient (R := R) (h := h) ν c m *
    (R.sliceSplitRate m.val Q.splitNormal : ℂ)
  have ha : a ⟨μ,hμ⟩ ≠ 0 := mul_ne_zero hc (Complex.ofReal_ne_zero.mpr hn)
  have he : ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, schmidCartanWallExpansion L a x = 0 := by
    obtain ⟨U,hu,hne,hv⟩ := hv
    refine ⟨U,hu,hne,fun x hx => ?_⟩
    have hz := hv x hx
    rw [sliceWallDerivative, schmidCartanNormalDerivative_eq_wallExpansion,
      schmidCartanWallExpansion] at hz
    unfold schmidCartanWallExpansion
    simp only [a,L,mul_assoc]
    rw [sum_cartanOrbitCoefficient (R := R) (h := h) ν c (fun m =>
      (R.sliceSplitRate m Q.splitNormal : ℂ) * Complex.exp (R.sliceWallWeight β m x))]
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro w _
    rw [← mul_assoc, mul_comm (c w)]
  obtain ⟨m,hm,he',ha'⟩ := exists_second_of_vanishing L a he ⟨μ,hμ⟩ ha
  obtain ⟨hc',hn'⟩ := mul_ne_zero_iff.mp ha'
  exact ⟨m.val,m.property,hc',Complex.ofReal_ne_zero.mp hn',Q.rate_other hh hβ ν hμ m.property
    (fun e => hm (Subtype.ext e)) he'⟩

end RealCartanRootTriple

/-- If the normal derivative vanishes on each wall and the numerator has polynomial
ray growth, only exponents with zero real split rate can contribute. -/
theorem IsRealWallChamber.zero_rate [Fintype W] (hc : R.IsRealWallChamber α P)
    (hh : R.IsThetaStableCartan h) (ν : D) (c : W → ℂ) (hg : R.HasChamberRayGrowth α ν c)
    (hv : ∀ i, ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, R.sliceWallDerivative (P i) ν c x = 0)
    {μ : D} (hμ : μ ∈ Set.range fun w : W => w.val ν)
    (hm : cartanOrbitCoefficient (R := R) (h := h) ν c μ ≠ 0) : R.sliceSplitRate μ = 0 := by
  by_contra hn
  let J := Set.range fun w : W => w.val ν
  let T := Finset.univ.filter fun m : J =>
    cartanOrbitCoefficient (R := R) (h := h) ν c m ≠ 0 ∧ R.sliceSplitRate m.val ≠ 0
  obtain ⟨Y,hy⟩ := hc.interior
  obtain ⟨m,hm',hmax⟩ := Finset.exists_max_image T (fun m => R.sliceSplitRate m.val Y)
    ⟨⟨μ,hμ⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,hn⟩⟩
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hm').2
  have hpos (i : ι) : 0 ≤ R.sliceSplitRate m.val (P i).splitNormal := by
    by_contra! hneg
    obtain ⟨η,hη,hd,he,hf⟩ := (P i).exists_other_rate hh (hc.real i) ν c (hv i)
      m.property ha hneg.ne
    have he' : R.sliceSplitRate η ≠ 0 := fun e => he (by rw [e,LinearMap.zero_apply])
    have hl : R.sliceSplitRate η Y ≤ R.sliceSplitRate m.val Y :=
      hmax ⟨η,hη⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,he'⟩)
    rw [hf] at hl
    exact (sub_lt_sub_left (mul_neg_of_pos_of_neg (mul_pos zero_lt_two (hy i)) hneg)
      (R.sliceSplitRate m.val Y) |>.trans_le hl).ne (sub_zero _)
  obtain ⟨X,hX⟩ := split_trace_dual (R.sliceSplitRate m.val)
  have hne : X ≠ 0 := by
    intro hx
    apply hb
    ext Z
    rw [← hX, hx]
    simp
  have hch (i : ι) : 0 ≤ R.cartanSplitRoot h (α i) X := by
    have hN : (P i).splitNormal ≠ 0 := by
      intro e
      have he := (P i).splitNormal_value
      rw [e, map_zero] at he
      exact zero_ne_one he
    have hs := hpos i
    rw [← hX, split_trace_normal] at hs
    exact nonneg_of_mul_nonneg_left hs (trace_pos_split _ hN)
  have hle := hg.orbit_nonpos ν c m.property ha X hch
  rw [← hX] at hle
  exact (trace_pos_split X hne).not_ge hle

end Langlands.RealReductive.RealReductiveGroup
