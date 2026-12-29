import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyRows
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem
import Langlands.Representation.RealReductive.CartanImaginaryPhase
import Mathlib.Topology.Separation.Connected
import Mathlib.Algebra.Polynomial.Roots

/-! # Phase of the imaginary factors on a Cartan chamber -/

noncomputable section
open Set Filter Topology Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Source
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe q
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} (T : Source R H P)

set_option maxHeartbeats 1000000

/-- The second coordinate on the full rho cover times just the imaginary
root factors. This makes sense even on the other root walls. -/
def partialDenominator (x : R.rhoCover H P) : ℂ :=
  (x.val.2 : ℂ) * ∏ α ∈ P.filter (R.IsImaginaryCartanRoot H), cartanDenominatorFactor x.val.1 α

theorem partialDenominator_ne {x : R.rhoCover H P} (hx : x ∈ R.rhoCoverImaginaryRegularSet H P) :
    partialDenominator x ≠ 0 := by
  refine mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun α hα => ?_)
  obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hα
  unfold cartanDenominatorFactor
  exact sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr (hx α hp hi)))

theorem continuous_partialDenominator : Continuous (partialDenominator (R := R) (H := H) (P := P)) := by
  unfold partialDenominator
  refine (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)).mul
    (continuous_finsetProd _ fun α _ => ?_)
  have h := Units.continuous_val.comp ((R.continuous_cartanRootCharacter H α).comp
    (continuous_fst.comp (continuous_subtype_val (p := fun x => x ∈ R.rhoCover H P))))
  exact continuous_const.sub (h.inv₀ fun _ => Units.ne_zero _)

private theorem conj_factor_sq {a : ℂ} (ha : ‖a‖ = 1) :
    starRingEnd ℂ (a * (1 - a⁻¹) ^ 2) = a * (1 - a⁻¹) ^ 2 := by
  have hn := norm_ne_zero_iff.mp (ha ▸ one_ne_zero : ‖a‖ ≠ 0)
  have hc : starRingEnd ℂ a = a⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha, one_pow, Complex.ofReal_one,
      mul_inv_cancel₀ hn]
  rw [map_mul, map_pow, map_sub, map_one, map_inv₀, hc, inv_inv]
  field_simp
  ring

variable {X : H} (ha : ∀ α ∈ P, ¬ R.IsImaginaryCartanRoot H α → 0 < (α X).re)

include T ha in
private theorem conjugate_mem (α : H →ₗ[ℝ] ℂ)
    (hα : α ∈ P \ P.filter (R.IsImaginaryCartanRoot H)) :
    conjugateCartanRoot α ∈ P \ P.filter (R.IsImaginaryCartanRoot H) := by
  obtain ⟨hp, hi⟩ := Finset.mem_sdiff.mp hα
  have h := ha α hp fun he => hi (Finset.mem_filter.mpr ⟨hp, he⟩)
  have hc : 0 < (conjugateCartanRoot α X).re := h
  have hm : conjugateCartanRoot α ∈ P := by
    rcases (T.pos.1 _).mp (isCartanRoot_conjugate (T.pos.isCartanRoot hp)) with h' | h'
    · exact h'
    · have hn : ((-conjugateCartanRoot α) X).re < 0 := by
        rw [LinearMap.neg_apply, Complex.neg_re]
        exact neg_neg_of_pos hc
      exact (not_lt_of_ge (ha _ h' fun him => hn.ne (him.2 X)).le hn).elim
  exact Finset.mem_sdiff.mpr ⟨hm, fun h' => hc.ne' ((Finset.mem_filter.mp h').2.2 X)⟩

include T ha in
theorem conj_partialDenominator_sq (x : R.rhoCover H P) :
    starRingEnd ℂ (partialDenominator x ^ 2) = partialDenominator x ^ 2 := by
  let I := P.filter (R.IsImaginaryCartanRoot H)
  let q := fun α => (R.cartanRootCharacter H α x.val.1 : ℂ)
  have hx : (x.val.2 : ℂ) ^ 2 = ∏ α ∈ P, q α := by
    have h := congrArg (Units.coeHom ℂ) ((R.mem_rhoCover H).mp x.2)
    simpa only [rhoSquareCharacter_apply, map_pow, map_prod, Units.coeHom_apply] using h
  have h1 : starRingEnd ℂ (∏ α ∈ P \ I, q α) = ∏ α ∈ P \ I, q α := by
    rw [map_prod]
    refine Finset.prod_nbij' conjugateCartanRoot conjugateCartanRoot
      (T.conjugate_mem ha) (T.conjugate_mem ha) (fun α _ => conjugateCartanRoot_conjugate α)
      (fun α _ => conjugateCartanRoot_conjugate α) fun α hα => ?_
    exact (cartanRootCharacter_conjugate T.cartan (T.pos.isCartanRoot (Finset.mem_sdiff.mp hα).1) _).symm
  have h2 : partialDenominator x ^ 2 = (∏ α ∈ P \ I, q α) *
      ∏ α ∈ I, q α * (1 - (q α)⁻¹) ^ 2 := by
    rw [partialDenominator, mul_pow, hx, ← Finset.prod_sdiff (show I ⊆ P from Finset.filter_subset _ _),
      mul_assoc, Finset.prod_mul_distrib, Finset.prod_pow]
    rfl
  rw [h2, map_mul, h1, map_prod]
  exact congrArg ((∏ α ∈ P \ I, q α) * ·) (Finset.prod_congr rfl fun α hα =>
    conj_factor_sq (norm_cartanRootCharacter_of_imaginary T.cartan (Finset.mem_filter.mp hα).2 _))

private theorem phase_fourth {a : ℂ} (hn : a ≠ 0) (ha : starRingEnd ℂ (a ^ 2) = a ^ 2) :
    (a / (‖a‖ : ℂ)) ^ 4 = 1 := by
  have h : a ^ 4 = (‖a‖ : ℂ) ^ 4 := by
    calc
      a ^ 4 = a ^ 2 * starRingEnd ℂ (a ^ 2) := by rw [ha]; ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]; push_cast; ring
  rw [div_pow, h, div_self (pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr hn))]

include ha in
/-- For a positive system adapted to the split part, the normalized
partial denominator is constant near zero within each imaginary sector. -/
theorem exists_phase (c : T.Cell) : ∃ b : ℂ, b ^ 4 = 1 ∧
    ∀ᶠ z in 𝓝[T.imaginaryWalls.sector c.val] 0,
      let x := T.x * R.rhoCoverExp T.connected T.cartan T.pos z
      partialDenominator x / (‖partialDenominator x‖ : ℂ) = b := by
  let s := T.imaginaryWalls.sector c.val
  have hs : Convex ℝ s := by
    rw [show s = {x | ∀ i, 0 < T.imaginaryWalls.oriented c.val i x} from
      Set.ext (T.imaginaryWalls.sector_iff c.val)]
    simp only [ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_gt
      (T.imaginaryWalls.oriented c.val i).toLinearMap.isLinear 0
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp T.imaginary_regular_iff
  let U := s ∩ Metric.ball 0 r
  let d := fun z => partialDenominator (T.x * R.rhoCoverExp T.connected T.cartan T.pos z)
  let p := fun z => d z / (‖d z‖ : ℂ)
  have hn : ∀ z ∈ U, d z ≠ 0 := fun z hz => partialDenominator_ne ((h hz.2).mpr hz.1.1)
  have hp (z) (hz : z ∈ U) : p z ^ 4 = 1 :=
    phase_fourth (hn z hz) (T.conj_partialDenominator_sq ha _)
  have hd : Continuous d := continuous_partialDenominator.comp
    (continuous_const.mul (R.continuous_rhoCoverExp T.connected T.cartan T.pos))
  have hc : ContinuousOn p U := hd.continuousOn.div (Complex.continuous_ofReal.comp hd.norm).continuousOn
    fun z hz => by exact_mod_cast norm_ne_zero_iff.mpr (hn z hz)
  have hf : (p '' U).Finite := (Polynomial.nthRootsFinset 4 (1 : ℂ)).finite_toSet.subset (by
    rintro _ ⟨z, hz, rfl⟩
    exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 4) _).mpr (hp z hz))
  have hu := (hs.inter (convex_ball 0 r)).isPreconnected.image p hc
  obtain ⟨v, hv⟩ := c.property
  obtain ⟨t, ht, ht'⟩ := (((Source.tends v).eventually (Metric.ball_mem_nhds _ hr)).and
    self_mem_nhdsWithin).exists
  have htU : t • v ∈ U := ⟨Walls.smul_sector ht' hv, ht⟩
  refine ⟨_, hp _ htU, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hr] with z hz hs'
  by_contra hne
  exact hu.infinite_of_nontrivial ⟨p z, mem_image_of_mem _ ⟨hs', hz⟩, p (t • v),
    mem_image_of_mem _ htU, hne⟩ hf

end Langlands.Endoscopy.GeometricTransfer.Cayley.Source
