import Langlands.Endoscopy.SimultaneousTransfer.MatrixRoot

/-! # Uniform bounds along fixed points of an automorphism with an inner power -/
noncomputable section
open Matrix Topology Filter
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
set_option autoImplicit false

variable {G : Type*} [Group G] (σ : G →* G)

/-- Ordered product of the first `m` iterates starting at `w`. -/
def iterateProduct (w : G) : ℕ → G
  | 0 => 1
  | m + 1 => w * σ (iterateProduct w m)

theorem iterateProduct_conj {z : G} (hz : σ z = z) (x : G) (m : ℕ) :
    iterateProduct σ (x⁻¹ * z * σ x) m = x⁻¹ * z ^ m * σ^[m] x := by
  induction m with
  | zero => simp [iterateProduct]
  | succ m ih =>
    rw [iterateProduct, ih, map_mul, map_mul, map_inv, map_pow, hz,
      Function.iterate_succ_apply', pow_succ']
    simp [mul_assoc]

theorem continuous_iterateProduct [TopologicalSpace G] [IsTopologicalGroup G] (hσ : Continuous σ) (m : ℕ) :
    Continuous fun w => iterateProduct σ w m := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact continuous_id.mul (hσ.comp ih)

variable {n : Type*} [Fintype n] [DecidableEq n]
  {K : Type*} [Field K]

/-- The embedding sends fixed points and the element implementing a positive power
of the automorphism to diagonal matrices. -/
structure DiagonalPower (R : G →* GL n K) where
  m : ℕ
  positive : 0 < m
  S : GL n K
  power : ∀ x, R (σ^[m] x) = S * R x * S⁻¹
  diagonal : S.val.IsDiag
  diagonal_inv : (S⁻¹).val.IsDiag
  fixed : ∀ z, σ z = z → (R z).val.IsDiag

namespace DiagonalPower
variable {σ} {R : G →* GL n K} (L : DiagonalPower σ R)

theorem product_eq {z : G} (hz : σ z = z) (x : G) :
    R (iterateProduct σ (x⁻¹ * z * σ x) L.m) * L.S =
      (R x)⁻¹ * (R z ^ L.m * L.S) * R x := by
  rw [iterateProduct_conj σ hz, map_mul, map_mul, map_inv, map_pow, L.power]
  simp [mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [CharZero K]
include L

/-- A bound on the twisted conjugates of a varying fixed point near one
implies a uniform bound on the twisted conjugates of one. -/
theorem compact (hσ : Continuous σ) (hR : IsClosedEmbedding R)
    {C : Set G} (hc : IsCompact C) :
    ∃ D : Set G, IsCompact D ∧ ∀ᶠ z in 𝓝 (1 : G), σ z = z → ∀ x : G,
      x⁻¹ * z * σ x ∈ C → x⁻¹ * σ x ∈ D := by
  have h := hc.image ((hR.continuous.comp (continuous_iterateProduct σ hσ L.m)).mul
    (continuous_const (y := L.S)))
  obtain ⟨D, hd, he⟩ := MatrixRecovery.compact_conj_power_mul R hR.continuous 1
    (map_one R) L.positive L.diagonal L.diagonal_inv h
  refine ⟨_, (((hR.isCompact_preimage hd).prod hc).image
    (continuous_fst.inv.mul continuous_snd)), ?_⟩
  filter_upwards [he] with z hz
  intro hfix x hx
  have hi : ((R z)⁻¹).val.IsDiag := by
    rw [← map_inv]
    exact L.fixed _ (by rw [map_inv, hfix])
  have hmem : x⁻¹ * z * x ∈ R ⁻¹' D := by
    change R (x⁻¹ * z * x) ∈ D
    rw [map_mul, map_mul, map_inv]
    exact hz (L.fixed z hfix) hi _ ⟨_, hx, L.product_eq hfix x⟩
  refine ⟨(_, _), ⟨hmem, hx⟩, ?_⟩
  change (x⁻¹ * z * x)⁻¹ * (x⁻¹ * z * σ x) = _
  simp [mul_assoc]

/-- Translate the estimate to the slice through a fixed base point `p` for a twist `θ`. -/
theorem compact_translate (hσ : Continuous σ) (hR : IsClosedEmbedding R)
    (p : G) (θ : G → G) (he : ∀ x, σ x = p * θ x * p⁻¹) {C : Set G} (hc : IsCompact C) :
    ∃ D : Set G, IsCompact D ∧ ∀ᶠ q in 𝓝 p, σ (q * p⁻¹) = q * p⁻¹ → ∀ x : G,
      x⁻¹ * q * θ x ∈ C → x⁻¹ * p * θ x ∈ D := by
  obtain ⟨D, hd, hh⟩ := L.compact hσ hR (hc.image (continuous_id.mul (continuous_const (y := p⁻¹))))
  have ht : Tendsto (fun q => q * p⁻¹) (𝓝 p) (𝓝 1) := by
    simpa using! (continuous_id.mul (continuous_const (y := p⁻¹))).tendsto p
  refine ⟨_, hd.image (continuous_id.mul (continuous_const (y := p))), ?_⟩
  filter_upwards [ht.eventually hh] with q hq
  intro h x hx
  refine ⟨_, hq h x ⟨_, hx, ?_⟩, ?_⟩ <;> simp [he, mul_assoc]

end DiagonalPower
end Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
