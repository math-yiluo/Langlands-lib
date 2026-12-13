import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanConjugateCompact
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.ProductExpChart

/-! # Simultaneous local logarithms of Cartan root characters -/

noncomputable section

set_option autoImplicit false

open Filter Set Langlands.LinearLieGroup
open scoped Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

section Chart

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem chart_mem_cartan (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {Z : R.lieAlgebra} (hz : Z ∈ (R.expChart 1).target)
    (hf : ∀ Y ∈ 𝔱, R.adjoint (R.exp Z) Y = Y) : Z ∈ 𝔱 := by
  rw [← h𝔱.self_normalizing]
  apply (𝔱.mem_normalizer_iff Z).mpr
  intro Y hY
  have hd := R.hasDerivAt_adjoint_exp_smul_apply Y Z 0
  simp only [zero_smul, exp_zero, map_one] at hd
  have he : (fun t : ℝ => R.adjoint (R.exp (t • Y)) Z) =ᶠ[𝓝 0] fun _ => Z := by
    have ht := hd.continuousAt
    have hm : ∀ᶠ t : ℝ in 𝓝 0, R.adjoint (R.exp (t • Y)) Z ∈ (R.expChart 1).target := by
      apply ht.eventually
      simp only [zero_smul, exp_zero, map_one]
      exact (R.expChart 1).open_target.mem_nhds hz
    filter_upwards [hm] with t ht
    apply (R.expChart 1).symm.injOn ht hz
    have hc : R.exp Z * R.exp (t • Y) = R.exp (t • Y) * R.exp Z := by
      have he := R.exp_adjoint_eq (R.exp Z) (t • Y)
      rw [map_smul, hf _ hY] at he
      exact (eq_mul_inv_iff_mul_eq.mp he).symm
    rw [expChart_symm_apply, expChart_symm_apply, exp_adjoint_eq, ← hc, mul_inv_cancel_right]
  have heq := hd.unique ((hasDerivAt_const (0 : ℝ) Z).congr_of_eventuallyEq he)
  change ⁅Y,Z⁆ = 0 at heq
  rw [← lie_skew, heq, neg_zero]
  exact 𝔱.zero_mem

/-- Small elements of the Cartan subgroup are exponentials of small Cartan vectors. -/
theorem eventually_exists_cartan_log (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {U : Set 𝔱} (hU : U ∈ 𝓝 0) :
    ∀ᶠ g : R.cartanSubgroup 𝔱 in 𝓝 1, ∃ Y ∈ U, ((g : R.zeroGroup) : G) = R.exp (Y : R.lieAlgebra) := by
  rw [nhds_subtype] at hU
  obtain ⟨V, hV, hv⟩ := Filter.mem_comap.mp hU
  let e := R.expChart 1
  have h1 : (1 : G) ∈ e.source := R.expChartedSpace.mem_chart_source 1
  have hc : Tendsto (fun g : R.cartanSubgroup 𝔱 => ((g : R.zeroGroup) : G)) (𝓝 1) (𝓝 1) :=
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have he : Tendsto e (𝓝 1) (𝓝 0) := by
    have ht := (e.continuousAt h1).tendsto
    rw [show e 1 = 0 from R.expChart_self _] at ht
    exact ht
  filter_upwards [hc.eventually (e.open_source.mem_nhds h1), (he.comp hc).eventually hV]
    with g hg hvg
  let X := e ((g : R.zeroGroup) : G)
  have hx : R.exp X = ((g : R.zeroGroup) : G) := by
    simpa only [e, expChart_symm_apply, one_mul] using e.left_inv hg
  have hX : X ∈ 𝔱 := chart_mem_cartan h𝔱 (e.map_source hg) (by
    rw [hx]; exact R.mem_cartanSubgroup.mp g.property)
  exact ⟨⟨X,hX⟩, hv hvg, hx.symm⟩

end Chart

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open Real in
/-- Along an ultrafilter, the roots tending to one eventually admit simultaneous
principal logarithms realized by a single Cartan vector. -/
theorem eventually_exists_cartan_root_log (h𝔱 : R.IsThetaStableCartan 𝔱)
    {ι J : Type*} [Finite J] (F : Ultrafilter ι) (g : ι → R.cartanSubgroup 𝔱)
    (α : J → 𝔱 →ₗ[ℝ] ℂ) (ha : ∀ i, R.IsCartanRoot 𝔱 (α i)) :
    ∀ᶠ n in (F : Filter ι), ∃ Y : 𝔱, ∀ i,
      Tendsto (fun n => (R.cartanRootCharacter 𝔱 (α i) (g n) : ℂ)) ↑F (𝓝 1) →
        α i Y = Complex.log (R.cartanRootCharacter 𝔱 (α i) (g n) : ℂ) := by
  obtain ⟨e, he⟩ := R.exists_cartanSubgroupPolar h𝔱
  let : CompactSpace (R.cartanCompactPart 𝔱) :=
    isCompact_iff_compactSpace.mp (R.isCompact_cartanCompactPart 𝔱)
  let incl : R.cartanCompactPart 𝔱 →* R.cartanSubgroup 𝔱 :=
    Subgroup.inclusion (inf_le_left : R.cartanCompactPart 𝔱 ≤ R.cartanSubgroup 𝔱)
  have hinc : Continuous incl := continuous_induced_rng.mpr continuous_subtype_val
  let k := fun n => (e.symm (g n)).1
  let X : ι → 𝔱 := fun n => ⟨(e.symm (g n)).2, (e.symm (g n)).2.property.1⟩
  have him (i : J) (n : ι) : (α i (X n)).im = 0 :=
    cartanRoot_im_eq_zero_of_mem_pSpace h𝔱 (ha i) _ (e.symm (g n)).2.property.2.1
  let a := fun i => R.cartanRootCharacter 𝔱 (α i)
  have hsplit (i : J) (n : ι) : (a i (g n) : ℂ) = a i (incl (k n)) * Complex.exp (α i (X n)) := by
    have hx : ((((incl (k n))⁻¹ * g n : R.cartanSubgroup 𝔱) : R.zeroGroup) : G) =
        R.exp ((X n : 𝔱) : R.lieAlgebra) := by
      have hg := he (k n) (e.symm (g n)).2
      change ((e (e.symm (g n)) : R.zeroGroup) : G) = _ at hg
      rw [e.apply_symm_apply] at hg
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, hg]
      exact inv_mul_cancel_left (((k n : R.zeroGroup) : G)) _
    rw [← cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔱 (ha i) (X n) _ hx]
    unfold a
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  let k₀ := (F.map k).lim
  have hk : Tendsto (fun n => incl (k n)) (F : Filter ι) (𝓝 (incl k₀)) :=
    (hinc.tendsto k₀).comp (show Tendsto k (F : Filter ι) (𝓝 k₀) from (F.map k).le_nhds_lim)
  have hlim (i : J) (hi : Tendsto (fun n => (a i (g n) : ℂ)) ↑F (𝓝 1)) : a i (incl k₀) = 1 := by
    have hnorm (n : ι) : Complex.exp (α i (X n)) = (‖(a i (g n) : ℂ)‖ : ℂ) := by
      have ht : ‖(a i (incl (k n)) : ℂ)‖ = 1 :=
        norm_eq_one_of_compactSpace ((a i).comp incl)
          ((R.continuous_cartanRootCharacter 𝔱 (α i)).comp hinc) (k n)
      rw [hsplit, norm_mul, ht, one_mul, Complex.norm_exp, Complex.ofReal_exp]
      congr 1
      exact Complex.ext rfl (by rw [Complex.ofReal_im, him])
    have he' : Tendsto (fun n => Complex.exp (α i (X n))) ↑F (𝓝 1) := by
      simp_rw [hnorm]
      simpa only [Function.comp_def, norm_one, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto _).comp hi.norm
    have ht : Tendsto (fun n => (a i (incl (k n)) : ℂ)) ↑F (𝓝 (a i (incl k₀) : ℂ)) :=
      (Units.continuous_val.comp (R.continuous_cartanRootCharacter 𝔱 (α i))).continuousAt.tendsto.comp hk
    simp_rw [hsplit] at hi
    apply Units.ext
    simpa only [mul_one, Units.val_one] using tendsto_nhds_unique (ht.mul he') hi
  let U := {Z : 𝔱 | ∀ i, (α i Z).im ∈ Ioo (-π) π}
  have hU : U ∈ 𝓝 0 := by
    change ∀ᶠ Z : 𝔱 in 𝓝 0, ∀ i, (α i Z).im ∈ Ioo (-π) π
    apply eventually_all.mpr
    intro i
    apply (Complex.continuous_im.comp (α i).continuous_of_finiteDimensional).continuousAt.eventually
    simp only [Function.comp_apply, map_zero, Complex.zero_im]
    exact Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos
  have ht : Tendsto (fun n => (incl k₀)⁻¹ * incl (k n)) ↑F (𝓝 1) := by
    simpa only [inv_mul_cancel] using hk.const_mul (incl k₀)⁻¹
  filter_upwards [ht.eventually (eventually_exists_cartan_log h𝔱.1 hU)] with n hn
  obtain ⟨Z,hZ,hz⟩ := hn
  refine ⟨Z + X n, fun i hi => ?_⟩
  have hz' := cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔱 (ha i) Z _ hz
  change (a i (_ * _) : ℂ) = _ at hz'
  rw [map_mul, map_inv, hlim i hi, inv_one, one_mul] at hz'
  change _ = Complex.log (a i (g n) : ℂ)
  rw [hsplit, hz', ← Complex.exp_add, map_add]
  symm
  apply Complex.log_exp <;> rw [Complex.add_im, him, add_zero]
  · exact (hZ i).1
  · exact (hZ i).2.le

end Langlands.RealReductive.RealReductiveGroup
