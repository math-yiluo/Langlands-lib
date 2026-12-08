import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPairingInvariance
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite

/-! # Parabolic derivatives in the compact pairing -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {π π' : Blocks F B} {s t : Fin B.length → ℂ}

private theorem blockDerivativeExtension_eq {d : ℕ} (b : Block F d)
    (X : Matrix (Fin d) (Fin d) F) (v : Langlands.GeneralLinear d F → ℂ) (hv : v ∈ b.KFinite) :
    blockDerivativeExtension b X v = rightDerivative (matrixModel F d) X v := by
  change blockDerivativeExtension b X (⟨v, hv⟩ : b.KFinite).val = _
  rw [blockDerivativeExtension, extendLinear_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Block.gkLie, kFiniteLie_one_tmul_apply_coe]

/-- Along a parabolic direction at the compact identity, the slice derivative is the sum of
  the inducing-character derivative and the right derivatives in the diagonal blocks. -/
theorem slice_rightDerivative_parabolic (f : inducedKFinite π s)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock) {c : ℂ}
    (hc : HasDerivAt (fun z => inducingCharacter B s (leviExpCurve B hZ z)) c 0) :
    slice B s (rightDerivative (matrixModel F N) Z f.val) 1 =
      c • slice B s f.val 1 + ∑ i,
        coordApply i (blockDerivativeExtension (π i) (diagBlock B Z i)) (slice B s f.val 1) := by
  have hφ : slice B s f.val 1 ∈ leviSpan (fun i => (π i).KFinite) := by
    refine (Submodule.span_le.mpr ?_ :
      kFiniteLeviProduct π ≤ leviSpan (fun i => (π i).KFinite))
      (slice_mem_kFiniteLeviProduct f 1)
    rintro _ ⟨v, rfl⟩
    exact prodFun_mem_leviSpan (fun i => (v i).2)
  exact slice_rightDerivative_parabolic_of_mem (U := fun i => (π i).KFinite)
    (D := fun i => blockDerivativeExtension (π i) (diagBlock B Z i)) f.2.1.1 (f.2.1.2 []).1
    (fun i v hv => (π i).smooth v hv.1) hφ hZ hc
    (fun i v hv => blockDerivativeExtension_eq (π i) (diagBlock B Z i) v hv)

variable {H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ}
  {Q : ∀ i, (π i).KFinite →ₗ⋆[ℂ] (π' i).KFinite →ₗ[ℂ] ℂ}

/-- The diagonal block derivatives along a parabolic direction cancel in the differentiated
  pairing, leaving the sum of the two inducing-character derivatives. -/
theorem leviPairing_rightDerivative_parabolic
    (hH : ∀ v w, H (kFiniteProduct π v) (kFiniteProduct π' w) = ∏ i, Q i (v i) (w i))
    (hQ : ∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) v w,
      Q i ((π i).gkLie (1 ⊗ₜ X) v) w + Q i v ((π' i).gkLie (1 ⊗ₜ X) w) = 0)
    (f : inducedKFinite π s) (g : inducedKFinite π' t)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock) {c d : ℂ}
    (hc : HasDerivAt (fun z => inducingCharacter B s (leviExpCurve B hZ z)) c 0)
    (hd : HasDerivAt (fun z => inducingCharacter B t (leviExpCurve B hZ z)) d 0) :
    H (slice B s (rightDerivative (matrixModel F N) Z f.val) 1) (slice B t g.val 1) +
      H (slice B s f.val 1) (slice B t (rightDerivative (matrixModel F N) Z g.val) 1) =
      (star c + d) * H (slice B s f.val 1) (slice B t g.val 1) := by
  let φ := slice B s f.val 1
  let ψ := slice B t g.val 1
  have hφ : φ ∈ kFiniteLeviProduct π := slice_mem_kFiniteLeviProduct f 1
  have hψ : ψ ∈ kFiniteLeviProduct π' := slice_mem_kFiniteLeviProduct g 1
  rw [slice_rightDerivative_parabolic f hZ hc, slice_rightDerivative_parabolic g hZ hd]
  change H (c • φ + ∑ i, coordApply i (blockDerivativeExtension (π i) (diagBlock B Z i)) φ) ψ +
    H φ (d • ψ + ∑ i, coordApply i (blockDerivativeExtension (π' i) (diagBlock B Z i)) ψ) = _
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    map_sum, LinearMap.sum_apply, add_mul, RingHom.id_apply]
  have hsum :
      (∑ i, H (coordApply i (blockDerivativeExtension (π i) (diagBlock B Z i)) φ) ψ) +
      (∑ i, H φ (coordApply i (blockDerivativeExtension (π' i) (diagBlock B Z i)) ψ)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ =>
      leviPairing_skew_coordApply hH i (diagBlock B Z i) (hQ i _) hφ hψ
  change (star c * H φ ψ + _) + (d * H φ ψ + _) = star c * H φ ψ + d * H φ ψ
  rw [add_add_add_comm, hsum, add_zero]

/-- Pairing two finite combinations gives the double sum of the paired terms, with
  conjugation on the coefficients in the first combination. -/
theorem leviPairing_expansions {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (b : κ → ℂ) (e : ι → B.Levi F → ℂ) (g : κ → B.Levi F → ℂ) :
    H (∑ i, a i • e i) (∑ j, b j • g j) =
      ∑ i, ∑ j, (star (a i) * b j) * H (e i) (g j) := by
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    RingHom.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [starRingEnd_apply, mul_assoc, mul_left_comm (b _)]

/-- In a skew-Hermitian direction the derivative of the slice pairing on the compact
  exponential curve is given by differentiating each induced vector. -/
theorem hasDerivAt_leviPairing_compact (f : inducedKFinite π s) (g : inducedKFinite π' t)
    {Y : Matrix (Fin N) (Fin N) F} (hY : Y ∈ skewAdjoint (Matrix (Fin N) (Fin N) F)) :
    HasDerivAt
      (fun r => H (slice B s f.val (expCurve F Y r)) (slice B t g.val (expCurve F Y r)))
      (H (slice B s (rightDerivative (matrixModel F N) Y f.val) 1) (slice B t g.val 1) +
        H (slice B s f.val 1) (slice B t (rightDerivative (matrixModel F N) Y g.val) 1)) 0 := by
  obtain ⟨ι, _, x, e, hf⟩ := exists_slice_expansion f
  obtain ⟨κ, _, y, p, hg⟩ := exists_slice_expansion g
  let k (r : ℝ) : unitaryCompact F N := ⟨expCurve F Y r, expCurve_mem_unitaryCompact hY r⟩
  have hf₀ : slice B s f.val 1 = ∑ i, f.val (x i) • e i := by
    simpa only [k, expCurve_zero, mul_one] using hf (k 0)
  have hg₀ : slice B t g.val 1 = ∑ j, g.val (y j) • p j := by
    simpa only [k, expCurve_zero, mul_one] using hg (k 0)
  have hcurve (r : ℝ) :
      H (slice B s f.val (expCurve F Y r)) (slice B t g.val (expCurve F Y r)) =
        ∑ i, ∑ j, (star (f.val (x i * expCurve F Y r)) * g.val (y j * expCurve F Y r)) *
          H (e i) (p j) := by
    change H (slice B s f.val (k r)) (slice B t g.val (k r)) = _
    rw [hf (k r), hg (k r), leviPairing_expansions]
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (((hasDerivAt_mul_expCurve f.2.1.1 (x i) Y).star.mul
        (hasDerivAt_mul_expCurve g.2.1.1 (y j) Y)).mul_const (H (e i) (p j)))
  rw [slice_rightDerivative_compact_expansion f.2.1.1 hY x e hf,
    slice_rightDerivative_compact_expansion g.2.1.1 hY y p hg, hf₀, hg₀, leviPairing_expansions,
    leviPairing_expansions]
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hcurve)).congr_deriv ?_
  simp only [expCurve_zero, mul_one, add_mul, Finset.sum_add_distrib]

end Langlands.NormalizedIntertwining.Archimedean
