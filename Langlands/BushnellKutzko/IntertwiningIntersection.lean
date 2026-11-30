import Langlands.BushnellKutzko.CharacterIntertwining

/-! # Group intersections from a relative double-coset identity -/

open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uG

variable {G : Type uG} [Group G]

/-- A double-coset identity for a larger subgroup gives simultaneous factors
on an intertwining intersection. In BK93 the larger subgroup is `U^1(𝔄)`
and its intersection with `B_β^×` lies in `J^1` and `U(𝔅_β)`. -/
theorem exists_factors_on_conjugate_intersection {B U N L K : Subgroup G}
    (hUB : U ≤ B) (hNL : N ≤ L) (hrelU : B ⊓ L ≤ U) (hrelN : B ⊓ L ≤ N)
    (hK : ∀ x ∈ K, ∃ u ∈ U, ∃ n ∈ N, u * n = x)
    {y : G} (hy : y ∈ B)
    (hdouble : ∀ z ∈ B,
      z ∈ (L : Set G) * {y} * (L : Set G) →
        z ∈ (B ⊓ L : Subgroup G) * ({y} : Set G) * (B ⊓ L : Subgroup G))
    {x : G} (hx : x ∈ K) (hyx : y * x * y⁻¹ ∈ K) :
    ∃ u ∈ U, y * u * y⁻¹ ∈ U ∧ ∃ n ∈ N, y * n * y⁻¹ ∈ N ∧ u * n = x := by
  obtain ⟨u, hu, v, hv, huv⟩ := hK x hx
  obtain ⟨u', hu', v', hv', huv'⟩ := hK (y * x * y⁻¹) hyx
  let z := u'⁻¹ * y * u
  have hzB : z ∈ B := B.mul_mem (B.mul_mem (B.inv_mem (hUB hu')) hy) (hUB hu)
  have hz : z = v' * y * v⁻¹ := calc
    _ = u'⁻¹ * (y * (u * v) * y⁻¹) * y * v⁻¹ := by dsimp [z]; group
    _ = v' * y * v⁻¹ := by rw [huv, ← huv']; group
  have hzL : z ∈ (L : Set G) * {y} * (L : Set G) :=
    Set.mem_mul.mpr ⟨v' * y, Set.mul_mem_mul (hNL hv') (Set.mem_singleton y),
      v⁻¹, L.inv_mem (hNL hv), hz.symm⟩
  obtain ⟨a, ha, w, hw, haw⟩ := Set.mem_mul.mp (hdouble z hzB hzL)
  obtain ⟨w', hw', z₀, hz₀, hw'z⟩ := Set.mem_mul.mp ha
  have hz₀' : z₀ = y := Set.mem_singleton_iff.mp hz₀
  subst z₀
  have hrep : w' * y * w = z := by rw [hw'z, haw]
  have huconj : y * (u * w⁻¹) * y⁻¹ = u' * w' := calc
    _ = u' * z * w⁻¹ * y⁻¹ := by dsimp [z]; group
    _ = _ := by rw [← hrep]; group
  have hvconj : y * (w * v) * y⁻¹ = w'⁻¹ * v' := calc
    _ = (y * (u * w⁻¹) * y⁻¹)⁻¹ * (y * (u * v) * y⁻¹) := by group
    _ = _ := by rw [huconj, huv, ← huv']; group
  refine ⟨u * w⁻¹, U.mul_mem hu (U.inv_mem (hrelU hw)), ?_,
    w * v, N.mul_mem (hrelN hw) hv, ?_, ?_⟩
  · rw [huconj]
    exact U.mul_mem hu' (hrelU hw')
  · rw [hvconj]
    exact N.mul_mem (N.inv_mem (hrelN hw')) hv'
  · rw [← huv]
    group

/-- A character trivial on the second factor intertwines on the product
intersection when its restriction intertwines on the first factor. -/
theorem characterSelfIntertwining_of_factors {U N K : Subgroup G}
    (hUK : U ≤ K) (hNK : N ≤ K) (ξ : K →* ℂˣ)
    (hξ : ∀ n : K, (n : G) ∈ N → ξ n = 1) {y : G}
    (hU : y ∈ characterSelfIntertwining (ξ.comp (Subgroup.inclusion hUK)))
    (hfac : ∀ x ∈ K, y * x * y⁻¹ ∈ K →
      ∃ u ∈ U, y * u * y⁻¹ ∈ U ∧ ∃ n ∈ N, y * n * y⁻¹ ∈ N ∧ u * n = x) :
    y ∈ characterSelfIntertwining ξ := by
  intro x hyx
  obtain ⟨u, hu, hyu, n, hn, hyn, hux⟩ := hfac x x.2 hyx
  have hxK : ⟨u, hUK hu⟩ * ⟨n, hNK hn⟩ = x := Subtype.ext hux
  have hyxK : (⟨y * u * y⁻¹, hUK hyu⟩ : K) * ⟨y * n * y⁻¹, hNK hyn⟩ = ⟨_, hyx⟩ := by
    apply Subtype.ext
    change y * u * y⁻¹ * (y * n * y⁻¹) = y * (x : G) * y⁻¹
    rw [← hux]
    group
  have hξn : ξ ⟨n, hNK hn⟩ = 1 := hξ ⟨n, hNK hn⟩ hn
  have hξyn : ξ ⟨y * n * y⁻¹, hNK hyn⟩ = 1 := hξ ⟨y * n * y⁻¹, hNK hyn⟩ hyn
  rw [← hyxK, ← hxK, map_mul, map_mul, hξn, hξyn, mul_one, mul_one]
  exact hU ⟨u, hu⟩ hyu

end Langlands.BushnellKutzko
