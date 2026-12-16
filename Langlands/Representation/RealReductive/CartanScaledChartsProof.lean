import Langlands.Representation.RealReductive.CartanScaledChartsStatement
import Langlands.Representation.RealReductive.CartanRegularCoordinatesProof
import Langlands.Representation.RealReductive.CartanGalleryBoundsProof
import Langlands.Representation.RealReductive.CartanCoordinateScalesProof
import Langlands.Representation.RealReductive.SphericalXiZeroMinorProof
import Langlands.Representation.RealReductive.CartanLengthMatrixBoundsProof
import Langlands.Representation.RealReductive.CartanRootFrameProof
import Langlands.Representation.RealReductive.CartanRootGalleryProof
import Langlands.Representation.RealReductive.ZeroReductiveProjection

open Module Langlands.LinearLieGroup Langlands.RealReductive.AdjointEnd
open Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem scaled_inequality {J D K Q c P T C S X H l : ℝ} {k b n : ℕ}
    (hj : 0 ≤ J) (hk : 0 ≤ K) (hd : 0 ≤ D) (hq : 0 ≤ Q) (hc : 0 < c)
    (hC : 1 ≤ C) (hs : 0 < S) (hx : 0 < X) (hh : 0 < H) (hl : 0 ≤ l)
    (hn : l < n + 1) (hdet : K ≤ C) (he : J ^ 2 * D * K ^ 2 * Q = c ^ 2 * P ^ 2 * T ^ 2)
    (hp : S = C ^ k * P * T) (hqX : Real.sqrt Q * X ≤ H * (1 + l) ^ b) :
    X * S < (2 * (C ^ k / c) * C * H * 2 ^ b) * (n + 1 : ℝ) ^ b * J * Real.sqrt D := by
  have hC' := zero_lt_one.trans_le hC
  have heq : S = (C ^ k / c) * J * Real.sqrt D * K * Real.sqrt Q := by
    apply (sq_eq_sq₀ hs.le (by positivity)).mp
    rw [hp, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd,
      Real.sq_sqrt hq, div_pow]
    calc
      _ = (C ^ k) ^ 2 / c ^ 2 * (c ^ 2 * P ^ 2 * T ^ 2) := by field_simp
      _ = _ := by rw [← he]; ring
  have hq' : Real.sqrt Q * X ≤ H * (2 * (n + 1 : ℝ)) ^ b := by
    apply hqX.trans
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ < 2 * (X * S) := by linarith [mul_pos hx hs]
    _ = 2 * (C ^ k / c) * K * (Real.sqrt Q * X) * J * Real.sqrt D := by rw [heq]; ring
    _ ≤ 2 * (C ^ k / c) * C * (H * (2 * (n + 1 : ℝ)) ^ b) * J * Real.sqrt D := by gcongr
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1600000 in
theorem cartanScaledCharts
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : CartanScaledChartsStatement R := by
  intro h d R₀ m a t ht
  obtain ⟨B⟩ := cartanRootFrame R₀ t ht
  obtain ⟨f, hf⟩ := B.separates
  obtain ⟨W⟩ := cartanRootGallery R₀ t ht B f hf
  obtain ⟨r, Z, S, φ, σ, L, c, hS, hc, hz⟩ := cartanRegularCoordinates R₀
    (R.zeroReductive_isInnerType h) (R.zeroGroup_zeroReductive h) t ht B f hf W m a
  obtain ⟨U, A₀, hU, hA, hu⟩ := cartanGalleryBounds R₀ t B f W
  obtain ⟨B₀, hB₀, hb⟩ := cartanLengthMatrixBounds R h d
  obtain ⟨C, D, hC, hdet, hsc⟩ := cartanCoordinateScales A R₀.complexLieAlgebra S hS
    _ W.n _ m B.b φ L (fun i => (W.opposite i).val) σ B₀ A₀ hB₀ hA
  let P := proj B.b (fun j => 0 < W.chamber W.n (B.root j))
  obtain ⟨H, b, hH, hxi⟩ := sphericalXiZeroMinor R h d P S U hS hU
  have hC' := zero_lt_one.trans_le hC
  refine ⟨r, Z, D, b, 2 * (C ^ W.n / c) * C * H * 2 ^ b, by positivity, ?_⟩
  intro n g hg y x hy hxy
  subst g
  let g := x * ((y : R₀.zeroGroup) : R.zeroGroup) * x⁻¹
  obtain ⟨i, N, K, T, run, δ, J, hn, hk, he, ht', hj, heq⟩ := hz y x hy
  obtain ⟨hprefix, hparam⟩ := hu T.val run
  obtain ⟨V, hv, hV⟩ := hprefix W.n le_rfl
  obtain ⟨hu₁, hu₂, hm₁, hm₂⟩ := hb n g hg
  obtain ⟨s, hs, hlog, hbound, hprod⟩ := hsc n (R₀.toUnits g) (R₀.complexAdjointUnits g)
    K N T run.param δ hu₁ hu₂ hm₁ hm₂ hk hn he hparam ht'
  have hm := hxi g K hk V hv T he
  rw [hV, R.weylDiscriminant_zeroReductive h] at heq
  exact ⟨i, _, J, s, hj, hs, hlog, hbound,
    scaled_inequality (norm_nonneg _) (norm_nonneg _) (abs_nonneg _) (norm_nonneg _)
      hc hC (Finset.prod_pos fun j _ => hs j) (RealReductiveGroup.sphericalXi_pos d _)
      hH (R.cartanLength_nonneg _) hg (hdet K hk) heq hprod hm⟩

end Langlands.RealReductive
