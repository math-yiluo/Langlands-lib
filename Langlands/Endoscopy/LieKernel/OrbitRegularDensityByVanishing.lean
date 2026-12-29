import Langlands.HarmonicAnalysis.Distribution.RenardHaarDensityProof
import Langlands.Endoscopy.LieKernel.WeylReduction
import Langlands.Topology.LocallyProfiniteProof
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Langlands.Endoscopy.LieKernel.OrbitDensityReduction
import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.Endoscopy.LieKernel.OrbitalConvergence
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.DensityReductionProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.Endoscopy.LieKernel.AmbientExponentialProof

/-! # The regular part of the Fourier transform of a regular orbital integral -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrbitRegularDensityProof

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  Langlands.Endoscopy.LieKernel.Instances Matrix

universe u

set_option maxHeartbeats 900000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 100000

section Motion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

open AmbientExponentialProof CharZeroLocalField Weighted.LocalExp GroupScheme.Lie
  HarmonicAnalysis.UnitConjugation CartanExponentialProof in
theorem exponential_chart (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] :
    ∃ e : Space G → rationalPoints G, Tendsto e (𝓝 0) (𝓝 1) ∧
      ∀ᶠ w in 𝓝 (0 : Space G), IsLieExponential G w (e w) := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  obtain ⟨n, ρ, hρ, hgen⟩ := exists_generating_representation G
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hbd := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := AmbientExponentialProof.exists_chart hgen hR hR1.le hbd hρ hp
  have h0 : (0 : Space G) ∈ e.source := by
    rw [hsrc]
    change ‖ρ.kernelDifferential F 0‖ < R
    rwa [map_zero, norm_zero]
  have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
  refine ⟨e, ?_, ?_⟩
  · rw [← he0]
    exact (e.continuousAt h0).tendsto
  filter_upwards [e.open_source.mem_nhds h0] with v hv using (he v hv).1

open OrbitMeasuresProof in
theorem exists_motion (w : Space G) :
    ∃ h : F → rationalPoints G, Tendsto h (𝓝[≠] 0) (𝓝 1) ∧
      ∀ z : Space G, Tendsto (fun p : F × Space G => p.1⁻¹ • (h p.1 • p.2 - p.2))
        ((𝓝[≠] 0) ×ˢ 𝓝 z) (𝓝 ⁅w, z⁆) := by
  let := LocalGalois.localNormedField F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  obtain ⟨e, he, hex⟩ := exponential_chart G
  have hlin : ∀ v : Space G, Tendsto (fun s : F => s • v) (𝓝 0) (𝓝 0) := fun v => by
    simpa only [zero_smul] using (show Continuous (fun s : F => s • v) from
      continuous_id.smul continuous_const).tendsto (0 : F)
  have hn : ∀ᶠ s in 𝓝[≠] (0 : F), s ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c, hc, hce⟩ := (hn.and (((hlin w).eventually hex).filter_mono nhdsWithin_le_nhds)).exists
  let h := fun s : F => e (s • w)
  refine ⟨h, (he.comp (hlin w)).mono_left nhdsWithin_le_nhds, fun z => ?_⟩
  let b := Lie.finiteCoordinates G
  let E := Lie.coordinateEquiv b F
  let ρ := Lie.adjointRepresentation b
  have h1 : IsLieExponential G (c • w) (e ((1 : F) • (c • w))) := by rwa [one_smul]
  have hm := matrix_slope ρ (c • w) (fun s => e (s • (c • w))) h1
    ((hlin (c • w)).eventually hex)
  have hdiv : Tendsto (fun s : F => s / c) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hn.mono fun s hs => div_ne_zero hs hc⟩
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0}ᶜ : Set F)) ((continuous_id.div_const c).tendsto (0 : F)))
  have hm' : Tendsto (fun s : F => s⁻¹ • ((ρ.rationalMatrix (h s) : Matrix _ _ F) - 1))
      (𝓝[≠] 0) (𝓝 (ρ.kernelDifferential F w)) := by
    have hh := (hm.comp hdiv).const_smul c⁻¹
    rw [map_smul, inv_smul_smul₀ hc] at hh
    refine hh.congr fun s => ?_
    simp only [Function.comp_apply, h, smul_smul, div_mul_cancel₀ _ hc, inv_div]
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ hc]
  have hE : Continuous E := IsModuleTopology.continuous_of_linearMap E.toLinearMap
  have hEs : Continuous E.symm := IsModuleTopology.continuous_of_linearMap E.symm.toLinearMap
  have hv : Tendsto (fun p : F × Space G =>
      (p.1⁻¹ • ((ρ.rationalMatrix (h p.1) : Matrix _ _ F) - 1)) *ᵥ E p.2)
      ((𝓝[≠] 0) ×ˢ 𝓝 z) (𝓝 (ρ.kernelDifferential F w *ᵥ E z)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp
      ((hm'.comp tendsto_fst).prodMk_nhds ((hE.tendsto z).comp tendsto_snd))
  have hb : ρ.kernelDifferential F w *ᵥ E z = E ⁅w, z⁆ :=
    Lie.adjointKernelDifferential_mulVec b F w z
  rw [hb] at hv
  have h2 := (hEs.tendsto _).comp hv
  rw [LinearEquiv.symm_apply_apply] at h2
  refine h2.congr fun p => ?_
  simp only [Function.comp, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [← coord_smul, ← map_sub, ← map_smul, LinearEquiv.symm_apply_apply]

omit [CharZero F] in
theorem phase_lc (P : Kernel G ψ) :
    IsLocallyConstant (fun p : Space G × Space G => ψ.complex (P.pairing.form p.1 p.2)) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  exact (isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex).comp_continuous
    (IsModuleTopology.continuous_bilinear_of_finite_left P.pairing.form)

/-- If the direction `v` does not commute with `z`, the differential of the phase
in a suitable group direction takes a value outside the kernel of the character. -/
theorem nontrivial_phase (P : Kernel G ψ) {z v : Space G} (hz : Regular G z)
    (hv : v ∉ Cartan G z) : ∃ w : Space G, ψ.complex (P.pairing.form ⁅w, z⁆ v) ≠ 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Space G, P.pairing.form u ⁅z, v⁆ ≠ 0 := by
    by_contra! h
    exact hv (LinearMap.mem_ker.mpr (P.pairing.nonsingular.2 _ h))
  have hu' : P.pairing.form ⁅u, z⁆ v ≠ 0 := by
    rw [← lie_skew u z, map_neg, LinearMap.neg_apply,
      OrbitMeasuresProof.form_skew P.pairing hz, neg_neg]
    exact hu
  obtain ⟨a, ha⟩ : ∃ a : F, ψ.complex a ≠ 1 := by
    by_contra! h
    exact ψ.complex_ne_one (AddChar.ext _ _ h)
  refine ⟨(a / P.pairing.form ⁅u, z⁆ v) • u, ?_⟩
  rwa [smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu']

omit [CharZero F] in
/-- A nonzero Cartan direction cannot be approached by rescaling a fixed orbit
towards zero. The characteristic coefficients distinguish it from the origin. -/
theorem cartan_direction (hG : IsConnectedReductive G) (x : Space G) {z v : Space G}
    (hz : Regular G z) (hv : v ∈ Cartan G z) (hn : v ≠ 0) :
    ∃ D ∈ 𝓝 v, ∀ᶠ s in 𝓝[≠] (0 : F), ∀ g : rationalPoints G, s • (g • x) ∉ D := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  obtain ⟨N, σ, hi⟩ := Lie.exists_injective_kernelDifferential (G := G)
  have hneq : tangentCoefficients σ v ≠ tangentCoefficients σ 0 := by
    intro he
    refine hn (CartanProper.eq_zero_of_coeff hG hz σ hi hv fun i hlt => ?_)
    rw [he]
    simp [tangentCoefficients, Matrix.charpoly_zero, Polynomial.coeff_X_pow, hlt.ne]
  obtain ⟨A, B, hA, hB, hvA, h0B, hd⟩ := t2_separation hneq
  have ht := continuous_tangentCoefficients σ
  have hs : Tendsto (fun s : F => s • x) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [zero_smul] using (show Continuous (fun s : F => s • x) from
      continuous_id.smul continuous_const).tendsto (0 : F)
  refine ⟨tangentCoefficients σ ⁻¹' A, (hA.preimage ht).mem_nhds hvA, ?_⟩
  filter_upwards [((ht.tendsto _).comp hs) (hB.mem_nhds h0B)] with s hs g hg
  have he : s • (g • x) = g • (s • x) := ((conjugation G g).map_smul s x).symm
  rw [Set.mem_preimage, he, tangentCoefficients_smul] at hg
  exact Set.disjoint_left.mp hd hg hs

/-- A common test neighborhood works on a compact set of nonzero rescaled directions.
The translating element can be required to lie in any prescribed identity neighborhood
by taking the scalar sufficiently small. -/
theorem uniform_phase (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (x : Space G) {z : Space G} (hz : Regular G z)
    {S : Set (Space G)} (hS : IsCompact S) (hn : (0 : Space G) ∉ S) :
    ∃ U ∈ 𝓝 z, ∀ V ∈ 𝓝 (1 : rationalPoints G), ∀ᶠ s in 𝓝[≠] (0 : F),
      ∀ g : rationalPoints G, s • (g • x) ∈ S → ∃ h ∈ V, ∃ c : ℂ, c ≠ 1 ∧
        ∀ y ∈ U, ψ.complex (P.pairing.form (h • y - y) (g • x)) = c := by
  let p := fun D : Set (Space G) => ∃ U ∈ 𝓝 z, ∀ V ∈ 𝓝 (1 : rationalPoints G),
    ∀ᶠ s in 𝓝[≠] (0 : F), ∀ g : rationalPoints G, s • (g • x) ∈ D →
      ∃ h ∈ V, ∃ c : ℂ, c ≠ 1 ∧ ∀ y ∈ U, ψ.complex (P.pairing.form (h • y - y) (g • x)) = c
  refine hS.induction_on (p := p) ?_ ?_ ?_ ?_
  · exact ⟨Set.univ, univ_mem, fun _ _ => Eventually.of_forall fun _ _ hg => hg.elim⟩
  · rintro D E hDE ⟨U, hU, he⟩
    exact ⟨U, hU, fun V hV => (he V hV).mono fun _ hh g hg => hh g (hDE hg)⟩
  · rintro D E ⟨U, hU, hd⟩ ⟨T, hT, he⟩
    refine ⟨U ∩ T, inter_mem hU hT, fun V hV => ?_⟩
    filter_upwards [hd V hV, he V hV] with s h1 h2 g hg
    rcases hg with hg | hg
    · obtain ⟨h, hh, c, hc, hy⟩ := h1 g hg
      exact ⟨h, hh, c, hc, fun y hyt => hy y hyt.1⟩
    · obtain ⟨h, hh, c, hc, hy⟩ := h2 g hg
      exact ⟨h, hh, c, hc, fun y hyt => hy y hyt.2⟩
  · intro v hv
    by_cases hvc : v ∈ Cartan G z
    · obtain ⟨D, hD, hd⟩ := cartan_direction hG x hz hvc (fun e => hn (e ▸ hv))
      exact ⟨D, mem_nhdsWithin_of_mem_nhds hD, Set.univ, univ_mem,
        fun _ _ => hd.mono fun _ h g hg => (h g hg).elim⟩
    obtain ⟨w, hw⟩ := nontrivial_phase P hz hvc
    obtain ⟨h, hh, hlim⟩ := exists_motion w
    have hp := (((hlim z).comp tendsto_fst).prodMk_nhds
      (tendsto_snd (f := (𝓝[≠] (0 : F)) ×ˢ 𝓝 z) (g := 𝓝 v))).eventually
      ((phase_lc P).eventually_eq (⁅w, z⁆, v))
    obtain ⟨A, hA, D, hD, had⟩ := eventually_prod_iff.mp hp
    obtain ⟨B, hB, U, hU, hbu⟩ := eventually_prod_iff.mp hA
    refine ⟨{v | D v}, mem_nhdsWithin_of_mem_nhds hD, {y | U y}, hU, fun V hV => ?_⟩
    filter_upwards [hh hV, hB, self_mem_nhdsWithin] with s hs hb hs0 g hg
    refine ⟨h s, hs, _, hw, fun y hy => ?_⟩
    have ha := @had (s, y) (@hbu s hb y hy) (s • (g • x)) hg
    change ψ.complex (P.pairing.form (s⁻¹ • (h s • y - y)) (s • (g • x))) = _ at ha
    rwa [map_smul P.pairing.form, LinearMap.smul_apply, map_smul (P.pairing.form _),
      inv_smul_smul₀ (show s ≠ 0 from hs0)] at ha

omit [CharZero F] in
/-- A compact set of directions suffices to rescale the complement of an arbitrary
large compact set, with the rescaling required to be arbitrarily small. -/
theorem exists_shell (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] :
    ∃ S : Set (Space G), IsCompact S ∧ (0 : Space G) ∉ S ∧
      ∀ B ∈ 𝓝[≠] (0 : F), ∃ C : Set (Space G), IsCompact C ∧
        ∀ q ∉ C, ∃ s ∈ B, s • q ∈ S := by
  let := LocalGalois.localNormedField F
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let E := Fin (Module.finrank F (Space G)) → F
  let e : Space G ≃ₗ[F] E := (Module.finBasis F (Space G)).equivFun
  have he : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm F
  let A : Set E := Metric.closedBall 0 1 ∩ {v | 1 / ‖c‖ ≤ ‖v‖}
  have hA : IsCompact A :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  refine ⟨e.symm '' A, hA.image he, ?_, fun B hB => ?_⟩
  · rintro ⟨v, hv, h⟩
    have h0 := (LinearEquiv.map_eq_zero_iff e.symm).mp h
    have hp := one_pos.trans hc
    have hl : 1 / ‖c‖ ≤ ‖v‖ := hv.2
    rw [h0, norm_zero] at hl
    exact (not_lt_of_ge hl) (by positivity)
  obtain ⟨D, hD, hd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hB
  obtain ⟨r, hr, hrd⟩ := Metric.mem_nhds_iff.mp hD
  refine ⟨e.symm '' Metric.closedBall 0 (1 / r), (isCompact_closedBall _ _).image he,
    fun q hq => ?_⟩
  have hl : 1 / r < ‖e q‖ := by
    by_contra! h
    exact hq ⟨e q, by rwa [Metric.mem_closedBall, dist_zero_right], e.symm_apply_apply q⟩
  have hpos : 0 < ‖e q‖ := lt_trans (by positivity) hl
  obtain ⟨s, hs, hs1, hs2, -⟩ := rescale_to_shell hc one_pos (norm_pos_iff.mp hpos)
  refine ⟨s, hd ⟨hrd ?_, hs⟩, e (s • q), ?_, e.symm_apply_apply _⟩
  · rw [Metric.mem_ball, dist_zero_right]
    rw [norm_smul] at hs1
    exact lt_of_mul_lt_mul_right (hs1.trans ((div_lt_iff₀' hr).mp hl)) hpos.le
  · rw [map_smul]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hs1.le, hs2⟩

/-- For points of the orbit outside a compact set the phase acquires a constant
nontrivial factor after moving the test variable by a small conjugation. -/
theorem phase_at_infinity (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (x : Space G) {z : Space G} (hz : Regular G z) :
    ∃ U ∈ 𝓝 z, ∀ V ∈ 𝓝 (1 : rationalPoints G),
      ∃ C : Set (Space G), IsCompact C ∧ ∀ g : rationalPoints G, g • x ∉ C →
        ∃ h ∈ V, ∃ c : ℂ, c ≠ 1 ∧ ∀ y ∈ U,
          ψ.complex (P.pairing.form (h • y - y) (g • x)) = c := by
  obtain ⟨S, hS, h0, hsh⟩ := exists_shell G
  obtain ⟨U, hU, h⟩ := uniform_phase hG P x hz hS h0
  refine ⟨U, hU, fun V hV => ?_⟩
  obtain ⟨C, hC, hc⟩ := hsh _ (h V hV)
  refine ⟨C, hC, fun g hg => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hc _ hg
  exact hs g hs'

end Motion

section Averaging

open QuotientIntegration

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

omit [CharZero F] in
theorem phase_uniform_on_compact (P : Kernel G ψ) (z : Space G) {C : Set (Space G)}
    (hC : IsCompact C) : ∀ᶠ y in 𝓝 z, ∀ q ∈ C,
      ψ.complex (P.pairing.form y q) = ψ.complex (P.pairing.form z q) := by
  refine hC.eventually_forall_of_forall_eventually fun q _ => ?_
  have h := phase_lc P
  have h' := h.comp_continuous (show Continuous (fun p : Space G × Space G => (z, p.2)) from
    continuous_const.prodMk continuous_snd)
  filter_upwards [h.eventually_eq (z, q), h'.eventually_eq (z, q)] with p hp hp'
  exact hp.trans hp'.symm

theorem hat_translate (P : Kernel G ψ) (f : SchwartzBruhat (Space G)) (k : rationalPoints G)
    (q : Space G) : (P.hat f).val (k⁻¹ • q) =
      ∫ y, ψ.complex (P.pairing.form (k • y) q) * f.val y ∂P.dx := by
  rw [(FourierProof.testFourier G ψ P).2.1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h := P.pairing.invariant k y (k⁻¹ • q)
  rw [smul_inv_smul] at h
  simp only [h]

/-- A left translation in the group average multiplies it by `c`, so it vanishes. -/
theorem average_zero_of_phase (P : Kernel G ψ) (K : Subgroup (rationalPoints G))
    (dk : Measure K) [dk.IsMulLeftInvariant] (f : SchwartzBruhat (Space G))
    (q : Space G) (h : K) {c : ℂ} (hc : c ≠ 1)
    (hp : ∀ k : K, ∀ y ∈ Function.support f.val,
      ψ.complex (P.pairing.form (h.val • (k.val • y) - k.val • y) q) = c) :
    (∫ k : K, (P.hat f).val (k.val⁻¹ • q) ∂dk) = 0 := by
  let H := fun k : K => (P.hat f).val (k.val⁻¹ • q)
  have he : ∀ k, H (h * k) = c * H k := by
    intro k
    dsimp only [H]
    rw [hat_translate, hat_translate, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : f.val y = 0
    · simp [hy]
    rw [Subgroup.coe_mul, mul_smul, ← mul_assoc, ← hp k y hy,
      ← AddChar.map_add_eq_mul, ← LinearMap.add_apply, ← map_add, sub_add_cancel]
  have ha : c * (∫ k, H k ∂dk) = 1 * (∫ k, H k ∂dk) := by
    rw [← integral_const_mul, one_mul]
    simp_rw [← he]
    exact integral_mul_left_eq_self H h
  by_contra hne
  exact hc (mul_right_cancel₀ hne ha)

/-- For the averaged test, vanishing of its Fourier transform on the orbit
implies vanishing of the original orbital integral. -/
theorem J_zero_of_average_zero (hG : IsConnectedReductive G) (P : Kernel G ψ)
    {x : Space G} (hx : Regular G x) (K : Subgroup (rationalPoints G))
    (dk : Measure K) [IsProbabilityMeasure dk] (f : SchwartzBruhat (Space G))
    (h : ∀ g : rationalPoints G, (∫ k : K, f.val (k.val⁻¹ • (g • x)) ∂dk) = 0) :
    P.J x f = 0 := by
  classical
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := TraceFormula.leftQuotient_secondCountableTopology (torus G x)
  have := sFinite_measures_ν P.dg P.measures x hx
  let ν := (P.measures x hx).ν
  let Y := LeftQuotient (torus G x)
  let φ : Y → Space G := ActionOrbital.orbitFunction (rationalPoints G) x id
  let F₀ := ActionOrbital.orbitFunction (rationalPoints G) x f.val
  let H := fun (k : K) (q : Y) => f.val (k.val⁻¹ • φ q)
  have he : ∀ k : K, H k = F₀ ∘ rightTranslate (torus G x) k.val := by
    intro k
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change f.val (k.val⁻¹ • (a⁻¹ • x)) = f.val ((a * k.val)⁻¹ • x)
      rw [mul_inv_rev, mul_smul]
  have hm := (P.measures x hx).compat.right_invariant
  have hcφ : Continuous φ :=
    (RationalLie.closedOrbitEmbedding (rationalPoints G) x (isClosed_orbit_of_regular hG hx)).continuous
  have hH : Continuous (Function.uncurry H) :=
    f.continuous.comp ((continuous_subtype_val.comp continuous_fst).inv.smul
      (hcφ.comp continuous_snd))
  have hFi : Integrable F₀ ν := Kernel.converges hG P x hx f
  have hi : Integrable (Function.uncurry H) (dk.prod ν) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with k
      change Integrable (H k) ν
      rw [he]
      exact (hm _).integrable_comp_of_integrable hFi
    · refine (integrable_const (∫ q, ‖F₀ q‖ ∂ν)).congr (Eventually.of_forall fun k => ?_)
      change _ = ∫ q, ‖H k q‖ ∂ν
      rw [he]
      exact ((hm k.val).integral_comp (rightTranslate (torus G x) k.val).toMeasurableEquiv.measurableEmbedding
        (fun q => ‖F₀ q‖)).symm
  have hleft : ∀ k, (∫ q, H k q ∂ν) = ∫ q, F₀ q ∂ν := fun k => by
    rw [he]
    exact (hm k.val).integral_comp (rightTranslate (torus G x) k.val).toMeasurableEquiv.measurableEmbedding F₀
  have hright : ∀ q, (∫ k, H k q ∂dk) = 0 := by
    intro q
    induction q using Quotient.inductionOn with | h g => exact h g⁻¹
  have hswap := integral_integral_swap (f := H) hi
  rw [funext hleft, funext hright] at hswap
  have hzero : (∫ q, F₀ q ∂ν) = 0 := by simpa using hswap
  rw [Kernel.J, dite_eq_left hx]
  exact mul_eq_zero_of_right _ hzero

/-- The distribution kills tests of integral zero supported sufficiently close to
any one regular point. -/
theorem vanishes_locally (hG : IsConnectedReductive G) (P : Kernel G ψ)
    {x : Space G} (hx : Regular G x) {z : Space G} (hz : Regular G z) :
    ∃ U ∈ 𝓝 z, ∀ f : SchwartzBruhat (Space G), Function.support f.val ⊆ U →
      (∫ y, f.val y ∂P.dx) = 0 → P.J x (P.hat f) = 0 := by
  classical
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  obtain ⟨U, hU, hu⟩ := phase_at_infinity hG P x hz
  have hv : ∀ᶠ p : rationalPoints G × Space G in 𝓝 (1, z), p.1 • p.2 ∈ U :=
    ((continuous_fst.smul continuous_snd).tendsto _).eventually (by simpa using hU)
  rw [nhds_prod_eq] at hv
  obtain ⟨A, hA, B, hB, hab⟩ := eventually_prod_iff.mp hv
  obtain ⟨L, hLc, hLA⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ hA
  let K := L.toSubgroup
  have hK : IsCompact (K : Set (rationalPoints G)) := hLc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let dk : Measure K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure dk := by
    constructor
    have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
  obtain ⟨C, hC, hc⟩ := hu (K : Set (rationalPoints G)) L.mem_nhds_one
  let R := (fun p : rationalPoints G × Space G => p.1⁻¹ • p.2) '' ((K : Set _) ×ˢ C)
  have hR : IsCompact R := (hK.prod hC).image (continuous_fst.inv.smul continuous_snd)
  obtain ⟨W, hW, hw⟩ := (phase_uniform_on_compact P z hR).exists_mem
  refine ⟨{y | B y} ∩ W, inter_mem hB hW, fun f hf hf0 => ?_⟩
  apply J_zero_of_average_zero hG P hx K dk
  intro g
  by_cases hg : g • x ∈ C
  · have he : ∀ k : K, (P.hat f).val (k.val⁻¹ • (g • x)) = 0 := by
      intro k
      let q := k.val⁻¹ • (g • x)
      have hq : q ∈ R := ⟨(k.val, g • x), ⟨k.property, hg⟩, rfl⟩
      rw [(FourierProof.testFourier G ψ P).2.1]
      calc
        _ = ∫ y, ψ.complex (P.pairing.form z q) * f.val y ∂P.dx := by
          apply integral_congr_ae
          filter_upwards with y
          by_cases hy : f.val y = 0
          · simp only [hy, mul_zero]
          · rw [hw y (hf hy).2 q hq]
        _ = 0 := by rw [integral_const_mul, hf0, mul_zero]
    simp_rw [he, integral_zero]
  · obtain ⟨h, hh, c, hc', hp⟩ := hc g hg
    exact average_zero_of_phase P K dk f (g • x) ⟨h, hh⟩ hc' fun k y hy =>
      hp _ (hab (hLA k.property) (hf hy).1)

end Averaging

section LocalDensity

open Distribution Hecke.TestFunction

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  (m : Measure X) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]

theorem normalized_test {z : X} {U : Set X} (hU : U ∈ 𝓝 z) :
    ∃ f : SchwartzBruhat X, Function.support f.val ⊆ U ∧ ofMeasure m f = 1 := by
  obtain ⟨V, hc, hv, hz, hsub⟩ := exists_compact_clopen hU
  let f := characteristic hv hc
  have hf : ofMeasure m f ≠ 0 := RenardHaar.ofMeasure_characteristic_ne_zero m hv hc ⟨z, hz⟩
  refine ⟨(ofMeasure m f)⁻¹ • f, ?_, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]⟩
  intro y hy
  apply hsub
  rw [← support_characteristic hv hc]
  intro he
  apply hy
  change (ofMeasure m f)⁻¹ * f y = 0
  exact mul_eq_zero_of_right _ he

theorem local_value (D : Distribution X) {z : X} {U : Set X} (hU : U ∈ 𝓝 z)
    (h : ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U → ofMeasure m f = 0 → D f = 0) :
    ∃ c : ℂ, ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U → D f = ofMeasure m f * c := by
  obtain ⟨a, ha, ha1⟩ := normalized_test m hU
  refine ⟨D a, fun f hf => ?_⟩
  have hs : Function.support (f - ofMeasure m f • a).val ⊆ U := by
    intro y hy
    by_contra hny
    have hfy : f y = 0 := not_ne_iff.mp (mt (@hf y) hny)
    have hay : a y = 0 := not_ne_iff.mp (mt (@ha y) hny)
    apply hy
    change f y - ofMeasure m f * a y = 0
    rw [hfy, hay, mul_zero, sub_zero]
  have he := h _ hs (by rw [map_sub, map_smul, ha1, smul_eq_mul, mul_one, sub_self])
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he

/-- Choose the unique constant representing the distribution near each point of `R`.
No integrability across the boundary of `R` is needed. -/
theorem glue_values (D : Distribution X) (R : Set X) (ho : IsOpen R)
    (hl : ∀ z ∈ R, ∃ U ∈ 𝓝 z, ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U →
      ofMeasure m f = 0 → D f = 0) :
    ∃ θ : X → ℂ, (∀ z ∉ R, θ z = 0) ∧
      (∀ z ∈ R, ∀ᶠ y in 𝓝 z, θ y = θ z) ∧
      (∀ z ∈ R, ∃ U ∈ 𝓝 z, ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U →
        D f = ofMeasure m f * θ z) ∧
      ∀ f : SchwartzBruhat X, Function.support f.val ⊆ R → D f = ∫ y, f.val y * θ y ∂m := by
  classical
  have hp : ∀ z : R, ∃ U : Set X, IsOpen U ∧ z.val ∈ U ∧ U ⊆ R ∧ ∃ c : ℂ,
      ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U → D f = ofMeasure m f * c := by
    intro z
    obtain ⟨W, hW, hw⟩ := hl z.val z.property
    obtain ⟨U, hu, hU, hzu⟩ := mem_nhds_iff.mp (inter_mem hW (ho.mem_nhds z.property))
    refine ⟨U, hU, hzu, hu.trans Set.inter_subset_right,
      local_value m D (hU.mem_nhds hzu) fun f hf => ?_⟩
    exact hw f ((hf.trans hu).trans Set.inter_subset_left)
  choose U hU hzU hsub c hc using hp
  let θ : X → ℂ := fun z => if hz : z ∈ R then c ⟨z, hz⟩ else 0
  have hθ : ∀ z : R, ∀ y ∈ U z, θ y = c z := by
    intro z y hy
    let w : R := ⟨y, hsub z hy⟩
    obtain ⟨f, hf, hf1⟩ := normalized_test m (inter_mem ((hU z).mem_nhds hy)
      ((hU w).mem_nhds (hzU w)))
    have e := (hc w f (hf.trans Set.inter_subset_right)).symm.trans
      (hc z f (hf.trans Set.inter_subset_left))
    rw [hf1, one_mul, one_mul] at e
    rw [show θ y = c w from dite_eq_left w.property]
    exact e
  refine ⟨θ, fun _ hn => dite_eq_right hn, ?_, ?_, fun f hf => ?_⟩
  · intro z hz
    let w : R := ⟨z, hz⟩
    filter_upwards [(hU w).mem_nhds (hzU w)] with y hy
    exact (hθ w y hy).trans (hθ w z (hzU w)).symm
  · intro z hz
    let w : R := ⟨z, hz⟩
    rw [hθ w z (hzU w)]
    exact ⟨U w, (hU w).mem_nhds (hzU w), hc w⟩
  obtain ⟨n, V, hV, hd, hcov, href⟩ := Langlands.Topology.LocallyProfiniteProof.finiteDisjointRefinement
    X Langlands.Topology.isLocallyProfinite_of_mathlib _ (isCompact_support f) R U hU
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hf hy⟩, hzU _⟩)
  choose a ha using href
  let cut (i : Fin n) := multiplyTest (LocallyConstant.charFn ℂ
    (show IsClopen (V i) from ⟨(hV i).2.isClosed, (hV i).1⟩)) f
  have hcut (i : Fin n) (y : X) : cut i y = if y ∈ V i then f y else 0 := by
    change (V i).indicator (fun _ => (1 : ℂ)) y * f y = _
    split_ifs with hy <;> simp [hy]
  have he : (∑ i, cut i) = f := by
    ext y
    rw [Submodule.coe_sum, Finset.sum_apply]
    by_cases hfy : f y = 0
    · simp [hcut, hfy]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hfy)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), hcut, ite_eq_left hi]
    intro j _ hji
    rw [hcut, ite_eq_right (fun hj => Set.disjoint_left.mp (hd hji) hj hi)]
  have hs (i : Fin n) : Function.support (cut i).val ⊆ U (a i) := by
    intro y hy
    apply ha i
    by_contra hn
    exact hy (by rw [hcut, ite_eq_right hn])
  have heq (i : Fin n) : (fun y => cut i y * θ y) = fun y => cut i y * c (a i) := by
    funext y
    by_cases h : cut i y = 0
    · rw [h, zero_mul, zero_mul]
    rw [hθ _ _ (hs i h)]
  have hi (i : Fin n) : Integrable (fun y => cut i y * θ y) m := by
    rw [heq]
    exact (test_integrable m _).mul_const _
  calc
    D f = ∑ i, D (cut i) := by rw [← map_sum, he]
    _ = ∑ i, ∫ y, cut i y * θ y ∂m := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heq, integral_mul_const, hc _ _ (hs i), ofMeasure_apply]
    _ = ∫ y, f.val y * θ y ∂m := by
      rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
      apply integral_congr_ae
      filter_upwards with y
      change (∑ i, cut i y * θ y) = f y * θ y
      rw [← Finset.sum_mul, ← Finset.sum_apply, ← Submodule.coe_sum, he]

/-- A locally constant density inherits the symmetries of the distribution and
the measure. It suffices to compare a normalized test and its translate. -/
theorem invariant_values {H : Type*} [Group H] [MulAction H X] [ContinuousConstSMul H X]
    (D : Distribution X) (R : Set X) (θ : X → ℂ)
    (hz0 : ∀ z ∉ R, θ z = 0)
    (hloc : ∀ z ∈ R, ∃ U ∈ 𝓝 z, ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U →
      D f = ofMeasure m f * θ z)
    (hR : ∀ (g : H) z, g • z ∈ R ↔ z ∈ R)
    (htr : ∀ g : H, m.map (fun z => g • z) = m ∧
      ∀ f : SchwartzBruhat X, ∃ h : SchwartzBruhat X,
        (∀ y, h.val y = f.val (g⁻¹ • y)) ∧ D h = D f) :
    ∀ (g : H) z, θ (g • z) = θ z := by
  intro g z
  by_cases hz : z ∈ R
  · obtain ⟨U, hU, hu⟩ := hloc z hz
    obtain ⟨V, hV, hv⟩ := hloc (g • z) ((hR g z).mpr hz)
    have ht : Continuous (fun y : X => g • y) := continuous_const_smul g
    obtain ⟨f, hf, hf1⟩ := normalized_test m (inter_mem hU (ht.continuousAt.preimage_mem_nhds hV))
    obtain ⟨hmap, he⟩ := htr g
    obtain ⟨h, hh, heq⟩ := he f
    have hs : Function.support h.val ⊆ V := by
      intro y hy
      have hfy : f.val (g⁻¹ • y) ≠ 0 := by rw [← hh]; exact hy
      have hgy : g • (g⁻¹ • y) ∈ V := (hf hfy).2
      rwa [smul_inv_smul] at hgy
    have hh1 : ofMeasure m h = 1 := by
      rw [ofMeasure_apply, ← hmap, integral_map ht.measurable.aemeasurable
        h.continuous.aestronglyMeasurable]
      simp_rw [hh, inv_smul_smul]
      exact hf1
    rwa [hv h hs, hu f (hf.trans Set.inter_subset_left), hh1, hf1, one_mul, one_mul] at heq
  · rw [hz0 _ (mt (hR g z).mp hz), hz0 z hz]

end LocalDensity

open QuotientIntegration Distribution

/-- Translating the test amounts to right translation on the left quotient. -/
theorem J_translate {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) {x : Space G} (hx : Regular G x)
    (g : rationalPoints G) (f h : SchwartzBruhat (Space G))
    (he : ∀ q, h.val q = f.val (g⁻¹ • q)) :
    P.J x h = P.J x f := by
  classical
  have hfun : ActionOrbital.orbitFunction (rationalPoints G) x h.val =
      ActionOrbital.orbitFunction (rationalPoints G) x f.val ∘ rightTranslate (torus G x) g := by
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change h.val (a⁻¹ • x) = f.val ((a * g)⁻¹ • x)
      rw [he, mul_inv_rev, mul_smul]
  unfold Kernel.J
  rw [dite_eq_left hx, dite_eq_left hx, ActionOrbital.orbitalIntegral, ActionOrbital.orbitalIntegral, hfun]
  exact congrArg (fun c : ℂ => (lieDiscriminantFactor F x : ℂ) * c)
    (((P.measures x hx).compat.right_invariant g).integral_comp
      (rightTranslate (torus G x) g).toMeasurableEquiv.measurableEmbedding
      (ActionOrbital.orbitFunction (rationalPoints G) x f.val))

/-- The Fourier transform of a single regular orbital integral on the regular locus. -/
theorem orbitRegularDensityByVanishing : OrbitRegularDensityStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ P _ x hx
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have : NonarchimedeanAddGroup (Space G) :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, -, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  have : TotallySeparatedSpace (Space G) := NonarchimedeanAddGroup.instTotallySeparated
  have : TotallyDisconnectedSpace (Space G) :=
    TotallySeparatedSpace.totallyDisconnectedSpace (Space G)
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have hd := (FourierProof.testFourier G ψ P).1
  obtain ⟨J, hJ⟩ := DensityReduction.exists_dual_J P (Kernel.converges hG P) x
  let D : Distribution (Space G) := J.comp P.hat
  have hD : ∀ f, D f = P.J x (P.hat f) := fun f => hJ _
  obtain ⟨θ, hz0, hlc, hloc, hrep⟩ := glue_values P.dx D {z | Regular G z}
    (RegularLocal.isOpen_regular hG) (by
      intro z hz
      obtain ⟨U, hU, hu⟩ := vanishes_locally hG P hx hz
      exact ⟨U, hU, fun f hf hf0 => (hD f).trans (hu f hf hf0)⟩)
  refine ⟨θ, hz0, hlc, ?_, fun f hf => (hD f).symm.trans (hrep f hf)⟩
  refine invariant_values (H := rationalPoints G) P.dx D {z | Regular G z} θ hz0 hloc
    (fun g z => regular_smul_iff g z) fun g => ?_
  obtain ⟨hmap, he⟩ := (FourierProof.testFourier G ψ P).2.2.2.2.1 g
  refine ⟨hmap, fun f => ?_⟩
  obtain ⟨h, hh, hhhat⟩ := he f
  exact ⟨h, hh, (hD h).trans ((J_translate P hx g _ _ hhhat).trans (hD f).symm)⟩

end Langlands.Endoscopy.LieKernel.OrbitRegularDensityProof
