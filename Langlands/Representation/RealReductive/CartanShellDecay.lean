import Langlands.Representation.RealReductive.CartanShellVolume
import Langlands.Representation.RealReductive.IwasawaPositiveRootBasis
import Langlands.Representation.RealReductive.SphericalXiNormalizedTranslate
import Langlands.Representation.RealReductive.SphericalXiShellBounds

/-! # Spherical function decay on Cartan shells -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup RealReductiveGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace RealReductiveGroup.IwasawaCoordinates

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

private theorem exists_compact_shellSteps {n : ℕ} (α : Fin n → Module.Dual ℝ d.split)
    (hcompact : IsCompact (d.cartanShell α 0)) :
    ∃ S : Set d.split, IsCompact S ∧
      ∀ Y : d.split, (Y : R.lieAlgebra) ∈ R.lieZeroGroup →
        (∀ i, 0 ≤ α i Y) → 0 ≤ d.rho Y → d.rho Y ≤ 1 → Y ∈ S := by
  let e : (R.maximalCompact × R.pSpace) ≃ₜ G := (cartanDecomposition 𝔸 G R).1.choose
  have he : ⇑e = R.cartanMap := (cartanDecomposition 𝔸 G R).1.choose_spec
  let coord (g : R.zeroGroup) : R.lieAlgebra :=
    ((e.symm (g : G)).2 : R.pSpace)
  have hcoord : Continuous coord :=
    continuous_subtype_val.comp (continuous_snd.comp (e.symm.continuous.comp continuous_subtype_val))
  have hclosed : IsClosed (d.split.toSubmodule : Set R.lieAlgebra) :=
    Submodule.closed_of_finiteDimensional _
  refine ⟨Subtype.val ⁻¹' (coord '' d.cartanShell α 0),
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (hcompact.image hcoord), ?_⟩
  intro Y hY hroot hρ0 hρ1
  let g : R.zeroGroup := ⟨R.exp (Y : R.lieAlgebra), (R.mem_lieZeroGroup_iff_exp _).mp hY⟩
  have hg : g ∈ d.cartanShell α 0 := by
    refine ⟨Y, hY, hroot, by simpa only [Nat.cast_zero] using hρ0, ?_, 1, 1, by simp [g]⟩
    simpa only [Nat.cast_zero, zero_add] using hρ1
  let Yp : R.pSpace := ⟨Y, d.isMaximalAbelian.prop.1 Y.property⟩
  have heY : e ((1 : R.maximalCompact), Yp) = (g : G) := by
    rw [he]
    simp [Yp, g]
  refine ⟨g, hg, ?_⟩
  dsimp only [coord]
  rw [← heY, e.symm_apply_apply]

private theorem exists_small_normalizedSphericalLog_steps (hR : R.IsInnerType) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ 𝔫) (α : Fin n → Module.Dual ℝ d.split)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    {S : Set d.split} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : d.split, ∀ U : d.split, (∀ i, 0 ≤ α i U) → ∀ Y ∈ S,
      d.normalizedSphericalLog (T + U + Y) - d.normalizedSphericalLog (T + U) ≤ ε := by
  let C : Set d.split := {U | ∀ i, 0 ≤ α i U}
  let f (z : ℝ × d.split) : d.split := z.1 • d.direction + z.2
  let l := map f ((atTop : Filter ℝ) ×ˢ 𝓟 C)
  have hα (i : Fin n) : Tendsto (α i) l atTop := by
    rw [tendsto_map'_iff, tendsto_atTop]
    intro r
    refine eventually_prod_iff.mpr ⟨fun t => r / α i d.direction ≤ t, eventually_ge_atTop _,
      (· ∈ C), eventually_principal.mpr (fun _ h => h), ?_⟩
    intro t ht U hU
    change r ≤ α i (t • d.direction + U)
    rw [map_add, map_smul, smul_eq_mul]
    exact ((div_le_iff₀ (hpos i)).mp ht).trans (le_add_of_nonneg_right (hU i))
  have hlim := d.tendstoUniformlyOn_normalizedSphericalLog_sub hR b α hroot hα hS
  obtain ⟨p, hp, q, hq, hstep⟩ := eventually_prod_iff.mp
    (eventually_map.mp (Metric.tendstoUniformlyOn_iff.mp hlim ε hε))
  obtain ⟨t, ht⟩ := eventually_atTop.mp hp
  refine ⟨t • d.direction, fun U hU Y hY => ?_⟩
  have h := hstep (ht t le_rfl) ((eventually_principal.mp hq) U hU) Y hY
  have habs : |d.normalizedSphericalLog (t • d.direction + U + Y) -
      d.normalizedSphericalLog (t • d.direction + U)| < ε := by
    simpa only [f, Pi.zero_apply, dist_comm (0 : ℝ), Real.dist_eq, sub_zero] using h
  exact (le_abs_self _).trans habs.le

/-- Every exponential decay rate strictly between zero and one bounds `Xi` on
the Cartan shells, with a constant independent of the shell. -/
def CartanShellDecayStatement {n : ℕ} (α : Fin n → Module.Dual ℝ d.split) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ j : ℕ, ∀ g ∈ d.cartanShell α j, sphericalXi d (g : G) ≤ D * Real.exp (-c * j)

theorem cartanShellDecay (hR : R.IsInnerType) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ 𝔫) (α : Fin n → Module.Dual ℝ d.split)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    (hcompact : IsCompact (d.cartanShell α 0)) :
    d.CartanShellDecayStatement α := by
  intro c _ hc
  let ε := 1 - c
  have hε : 0 < ε := sub_pos.mpr hc
  obtain ⟨S, hS, hSstep⟩ := d.exists_compact_shellSteps α hcompact
  obtain ⟨T, hsmall⟩ := d.exists_small_normalizedSphericalLog_steps hR b α hpos hroot hS hε
  let M := |d.rho T| + d.iwasawaLogModulus (R.exp (-(T : R.lieAlgebra)))
  let A := d.normalizedSphericalLog T + M + ε
  refine ⟨Real.exp A, (Real.exp_pos A).le, ?_⟩
  intro j g hg
  obtain ⟨H, hH, hch, hj, hj1, k₁, k₂, hg⟩ := hg
  let N := (j : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let Y : d.split := N⁻¹ • H
  have hY : (Y : R.lieAlgebra) ∈ R.lieZeroGroup :=
    R.lieZeroGroup.smul_mem N⁻¹ hH
  have hYc (i : Fin n) : 0 ≤ α i Y := by
    change 0 ≤ α i (N⁻¹ • H)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hN.le) (hch i)
  have hYρ : d.rho Y = d.rho H / N := by
    change d.rho (N⁻¹ • H) = d.rho H / N
    rw [map_smul, smul_eq_mul, div_eq_inv_mul]
  have hYS : Y ∈ S := hSstep Y hY hYc
    (hYρ ▸ div_nonneg ((Nat.cast_nonneg j).trans hj) hN.le)
    (hYρ ▸ (div_le_one hN).mpr hj1)
  have hwalk (m : ℕ) :
      d.normalizedSphericalLog (T + (m : ℝ) • Y) ≤ d.normalizedSphericalLog T + ε * m := by
    induction m with
    | zero => simp
    | succ m hm =>
      have hstep := hsmall ((m : ℝ) • Y) (fun i => by
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg m) (hYc i)) Y hYS
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      linarith only [hm, hstep]
  have hwalkH : d.normalizedSphericalLog (T + H) ≤ d.normalizedSphericalLog T + ε * N := by
    have hscale : N • Y = H := by
      change N • (N⁻¹ • H) = H
      rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
    have hcast : ((j + 1 : ℕ) : ℝ) = N := Nat.cast_succ j
    simpa only [hcast, hscale] using hwalk (j + 1)
  have htranslate := d.abs_normalizedSphericalLog_add_sub_le H T
  rw [add_comm H T] at htranslate
  have hv : d.normalizedSphericalLog H ≤ d.normalizedSphericalLog T + M + ε * N := by
    have h := (neg_le_abs _).trans htranslate
    change -(d.normalizedSphericalLog (T + H) - d.normalizedSphericalLog H) ≤ M at h
    linarith only [h, hwalkH]
  have hXi : sphericalXi d (g : G) = sphericalXi d (R.exp (H : R.lieAlgebra)) := by
    let k₁' : R.maximalCompact := ⟨((k₁ : R.zeroGroup) : G), k₁.property⟩
    let k₂' : R.maximalCompact := ⟨((k₂ : R.zeroGroup) : G), k₂.property⟩
    rw [hg]
    change sphericalXi d ((k₁' : G) * R.exp (H : R.lieAlgebra) * (k₂' : G)) = _
    rw [sphericalXi_mul_compact, sphericalXi_compact_mul]
  rw [hXi, ← R.sphericalXi_inversion hR d (R.exp (H : R.lieAlgebra)), ← R.exp_neg,
    ← Real.exp_log (sphericalXi_pos d _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change d.rho H + Real.log (sphericalXi d (R.exp (-(H : R.lieAlgebra)))) ≤
    d.normalizedSphericalLog T + M + ε * N at hv
  dsimp only [A, ε, N] at hv ⊢
  linarith only [hv, hj]

end RealReductiveGroup.IwasawaCoordinates

theorem sphericalXiShellBounds : SphericalXiShellBoundsStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR _ _ μ hμ d
  let : μ.IsHaarMeasure := hμ
  let : T2Space G := R.t2Space
  obtain ⟨n, b, α, hpos, hroot, hρ⟩ := d.positiveRootBasis
  obtain ⟨hcompact, hcover, hvolume⟩ := d.cartanShellVolume hR b α hpos hroot hρ μ
  exact ⟨d.cartanShell α, fun j => (hcompact j).measurableSet, hcover, hvolume,
    d.cartanShellDecay hR b α hpos hroot (hcompact 0)⟩

theorem sphericalXiLp : SphericalXiLpStatement.{u, v} :=
  sphericalXiLp_of_shellBounds sphericalXiShellBounds

end Langlands.RealReductive
