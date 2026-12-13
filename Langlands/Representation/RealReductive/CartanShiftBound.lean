import Langlands.Representation.RealReductive.AnalyticQuotientBound
import Langlands.Representation.RealReductive.CartanRootWall

/-! # Uniform lower bounds near a Cartan shift -/

noncomputable section

set_option autoImplicit false
open Filter Set Langlands.LinearLieGroup
open scoped Topology
namespace Langlands.RealReductive.RealReductiveGroup

variable {ι J E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weyl denominator with compressed root values, normalized by the absolute
value of the product at the center of the test neighborhood. -/
def normalizedSliceDenominator (α : J → E →ₗ[ℝ] ℂ) (ρ : E →ₗ[ℝ] ℂ)
    (b : J → ℂ) (x y : E) : ℂ :=
  Complex.exp (ρ y) * (∏ i, shiftedRootFactor (b i) (α i y)) /
    ↑‖∏ i, shiftedRootFactor (b i) (α i x)‖

private theorem normalizedSliceDenominator_eq (α : J → E →ₗ[ℝ] ℂ) (ρ : E →ₗ[ℝ] ℂ)
    (a : J → ℂ) (x y : E) :
    normalizedSliceDenominator α ρ (fun i => compressRoot (a i)) x y =
      Complex.exp (ρ y) * (∏ i, (1 - a i * Complex.exp (α i y))) /
        ↑‖∏ i, (1 - a i * Complex.exp (α i x))‖ := by
  have h : 0 < ∏ i, (1 + ‖a i‖) := Finset.prod_pos fun i _ => by positivity
  simp only [normalizedSliceDenominator, shiftedRootFactor_compressRoot, Finset.prod_div_distrib,
    ← Complex.ofReal_prod, norm_div, Complex.norm_real, Real.norm_of_nonneg h.le,
    Complex.ofReal_div, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr h.ne') _ _

set_option maxHeartbeats 600000 in
private theorem tendsto_normalizedSliceDenominator [FiniteDimensional ℝ E]
    (α : J → E →ₗ[ℝ] ℂ) (ρ : E →ₗ[ℝ] ℂ) {F : Filter ι} {a : ι → J → ℂ} {b : J → ℂ}
    (hb : ∀ i, Tendsto (fun n => a n i) F (𝓝 (b i))) {x : E}
    (hx : ∀ i, shiftedRootFactor (b i) (α i x) ≠ 0) :
    normalizedSliceDenominator α ρ b x x ≠ 0 ∧
      Tendsto (fun p : ι × E => normalizedSliceDenominator α ρ (a p.1) x p.2)
        (F ×ˢ 𝓝 x) (𝓝 (normalizedSliceDenominator α ρ b x x)) := by
  have hp : (∏ i, shiftedRootFactor (b i) (α i x)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  refine ⟨div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hp) hn, ?_⟩
  have hprod (y : ι × E → E) (hy : Tendsto y (F ×ˢ 𝓝 x) (𝓝 x)) :
      Tendsto (fun p : ι × E => ∏ i, shiftedRootFactor (a p.1 i) (α i (y p)))
        (F ×ˢ 𝓝 x) (𝓝 (∏ i, shiftedRootFactor (b i) (α i x))) := by
    refine tendsto_finsetProd (f := fun i (p : ι × E) => shiftedRootFactor (a p.1 i) (α i (y p)))
      (a := fun i => shiftedRootFactor (b i) (α i x)) Finset.univ ?_
    intro i _
    have ht : Tendsto (fun p : ι × E => (a p.1 i, α i (y p))) (F ×ˢ 𝓝 x) (𝓝 (b i, α i x)) :=
      ((hb i).comp tendsto_fst).prodMk_nhds (((α i).continuous_of_finiteDimensional.tendsto x).comp hy)
    have he := (continuous_shiftedRootFactor.tendsto (b i, α i x)).comp ht
    exact he
  have h1 := hprod Prod.snd tendsto_snd
  have h2 := hprod (fun _ => x) tendsto_const_nhds
  have h3 : Tendsto (fun p : ι × E => Complex.exp (ρ p.2)) (F ×ˢ 𝓝 x) (𝓝 (Complex.exp (ρ x))) :=
    ((Complex.continuous_exp.comp ρ.continuous_of_finiteDimensional).tendsto x).comp tendsto_snd
  have h4 := (Complex.continuous_ofReal.tendsto _).comp h2.norm
  have hfinal := (h3.mul h1).div h4 hn
  exact hfinal

set_option maxHeartbeats 600000 in
private theorem exists_uniform_gap {F : Filter ι} {a : J → ι → ℂ} {b : J → ℂ}
    (hb : ∀ i, Tendsto (fun n => compressRoot (a i n)) F (𝓝 (b i)))
    (z : J → ℂ) (hz : ∀ i, shiftedRootFactor (b i) (z i) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in F, ∀ i, δ * (1 + ‖a i n * Complex.exp (z i)‖) ≤
      ‖1 - a i n * Complex.exp (z i)‖ := by
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i,
      δ * (1 + ‖Complex.exp (z i)‖) < ‖shiftedRootFactor (b i) (z i)‖ := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun t : ℝ => t * (1 + ‖Complex.exp (z i)‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, id_eq] using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).mul_const (1 + ‖Complex.exp (z i)‖)
    exact ht.eventually_lt_const (norm_pos_iff.mpr (hz i))
  obtain ⟨δ,hδ,hd⟩ := (hs.and self_mem_nhdsWithin).exists
  refine ⟨δ,hd,eventually_all.mpr fun i => ?_⟩
  have ht : Tendsto (fun n => shiftedRootFactor (compressRoot (a i n)) (z i)) F
      (𝓝 (shiftedRootFactor (b i) (z i))) :=
    continuous_shiftedRootFactor.continuousAt.tendsto.comp ((hb i).prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.norm.eventually_const_lt (hδ i)] with n hn
  rw [shiftedRootFactor_compressRoot, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), lt_div_iff₀ (by positivity)] at hn
  refine le_trans ?_ hn.le
  rw [mul_assoc, norm_mul]
  apply mul_le_mul_of_nonneg_left _ hd.le
  nlinarith [norm_nonneg (Complex.exp (z i)), norm_nonneg (a i n)]

private theorem quotient_re_eq (c θ d : ℂ) (r : ℝ) (hd : d ≠ 0) :
    (c * ((d * θ) / (d / (r : ℂ)))).re = r * (c * θ).re := by
  have he : c * (d * θ / (d / (r : ℂ))) = (r : ℂ) * (c * θ) := by
    rw [div_div_eq_mul_div, mul_assoc d, mul_div_cancel_left₀ _ hd]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

set_option maxHeartbeats 800000 in
/-- A fixed Cartan shift simultaneously gives uniform relative separation of all
roots from one and a uniform local lower bound for the rotated quotient. -/
theorem exists_cartan_shift_bound (h𝔱 : R.IsThetaStableCartan 𝔱)
    (F : Ultrafilter ι) (g : ι → R.cartanSubgroup 𝔱)
    (α : J → 𝔱 →ₗ[ℝ] ℂ) (ha : ∀ i, R.IsCartanRoot 𝔱 (α i))
    (a : J → ι → ℂ) (he : ∀ i n, a i n = R.cartanRootCharacter 𝔱 (α i) (g n))
    (hne : ∀ i n, a i n ≠ 1) (ρ : 𝔱 →ₗ[ℝ] ℂ) (θ : ι → 𝔱 → ℂ)
    {S : Submodule ℂ (𝔱 → ℂ)} [FiniteDimensional ℂ S]
    (han : ∀ f ∈ S, AnalyticOnNhd ℝ f univ) (f : ι → S) (hf : ∀ n, f n ≠ 0)
    (hexp : ∀ n (y : 𝔱), (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, a i n * Complex.exp (α i (t • y)) ≠ 1) →
      (f n : 𝔱 → ℂ) y = Complex.exp (ρ y) * (∏ i, (1 - a i n * Complex.exp (α i y))) * θ n y) :
    ∃ (x : 𝔱) (V : Set 𝔱), V ∈ 𝓝 x ∧ ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ∀ᶠ n in (F : Filter ι),
        (∀ i, δ * (1 + ‖a i n * Complex.exp (α i x)‖) ≤ ‖1 - a i n * Complex.exp (α i x)‖) ∧
        ∀ y ∈ V, (∀ i, a i n * Complex.exp (α i y) ≠ 1) ∧
          ε * ‖(f n : 𝔱 → ℂ) 0‖ ≤ ‖∏ i, (1 - a i n * Complex.exp (α i x))‖ * (c * θ n y).re := by
  obtain ⟨b,U,hU,hUn,hb,hx,hseg⟩ := exists_open_cartan_shifts h𝔱 F g α ha a he hne
  let D := fun x n => normalizedSliceDenominator α ρ (fun i => compressRoot (a i n)) x
  have hD (x : 𝔱) (hx' : x ∈ U) : ∃ d : ℂ, d ≠ 0 ∧
      Tendsto (fun p : ι × 𝔱 => D x p.1 p.2) ((F : Filter ι) ×ˢ 𝓝 x) (𝓝 d) := by
    exact ⟨_, tendsto_normalizedSliceDenominator α ρ (a := fun n i => compressRoot (a i n)) hb (hx x hx')⟩
  obtain ⟨x,hxu,c,hc,ε,hε,hq⟩ := exists_analytic_quotient_lower_bound han F f hf hU hUn D hD
  obtain ⟨δ,hδ,hgap⟩ := exists_uniform_gap hb (fun i => α i x) (hx x hxu)
  obtain ⟨N,hN,V,hV,h⟩ := Filter.mem_prod_iff.mp hq
  refine ⟨x,V ∩ U,inter_mem hV (hU.mem_nhds hxu),c,hc,δ,ε,hδ,hε,?_⟩
  filter_upwards [hgap,hseg,hN] with n hn hs hn'
  refine ⟨hn, fun y hy => ?_⟩
  have hny : ∀ i, a i n * Complex.exp (α i y) ≠ 1 := by
    simpa only [one_smul] using hs y hy.2 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨hny, ?_⟩
  have hp : (∏ i, (1 - a i n * Complex.exp (α i y))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hny i).symm
  have hl : ε * ‖(f n : 𝔱 → ℂ) 0‖ ≤ (c * ((f n : 𝔱 → ℂ) y / D x n y)).re :=
    h (show (n,y) ∈ N ×ˢ V from ⟨hn',hy.1⟩)
  unfold D at hl
  rw [hexp n y (hs y hy.2), normalizedSliceDenominator_eq α ρ (fun i => a i n),
    quotient_re_eq _ _ _ _ (mul_ne_zero (Complex.exp_ne_zero _) hp)] at hl
  exact hl

end Langlands.RealReductive.RealReductiveGroup
