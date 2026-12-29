import Langlands.Endoscopy.LieKernel.WeylConcrete
import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

/-! # Cancellation of the averaged phase on a regular adjoint orbit -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrbitPhase

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter Set _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

section Scaling

open Asymptotics Metric

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A strict differential gives the slope in a fixed direction even while the base
point moves. -/
theorem slope {f : E × E → E} {D : E →L[𝕜] E} (z u : E)
    (hf : HasStrictFDerivAt f
      (ContinuousLinearMap.fst 𝕜 E E + D ∘L ContinuousLinearMap.snd 𝕜 E E) (z, 0))
    (h0 : ∀ w, f (w, 0) = w) :
    Tendsto (fun p : 𝕜 × E => p.1⁻¹ • (f (p.2, p.1 • u) - p.2))
      ((𝓝[≠] (0 : 𝕜)) ×ˢ 𝓝 z) (𝓝 (D u)) := by
  let l := (𝓝[≠] (0 : 𝕜)) ×ˢ 𝓝 z
  let a : 𝕜 × E → (E × E) × (E × E) := fun p => ((p.2, p.1 • u), (p.2, 0))
  have ht : Tendsto (@Prod.fst 𝕜 E) l (𝓝[≠] 0) := tendsto_fst
  have hw : Tendsto (@Prod.snd 𝕜 E) l (𝓝 z) := tendsto_snd
  have hu : Tendsto (fun p : 𝕜 × E => p.1 • u) l (𝓝 0) := by
    simpa using (ht.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := u))
  have ha : Tendsto a l (𝓝 ((z, 0), (z, 0))) :=
    (hw.prodMk_nhds hu).prodMk_nhds (hw.prodMk_nhds tendsto_const_nhds)
  have hb : ((fun q : (E × E) × (E × E) => q.1 - q.2) ∘ a) =O[l] Prod.fst := by
    refine isBigO_iff.mpr ⟨‖u‖, Eventually.of_forall fun p => ?_⟩
    simp [a, Prod.norm_def, norm_smul, mul_comm]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h := ((hf.isLittleO.comp_tendsto ha).trans_isBigO hb).tendsto_inv_smul_nhds_zero
  have h' := h.add (tendsto_const_nhds (x := D u))
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with p hp
  have hp0 : p.1 ≠ 0 := hp
  simp [a, h0, smul_sub, inv_smul_smul₀ hp0]

/-- Every vector outside a compact set can be scaled into a fixed compact shell by
an arbitrarily small nonzero scalar. -/
theorem shell [ProperSpace E] :
    ∃ S : Set E, IsCompact S ∧ (∀ w ∈ S, w ≠ 0) ∧
      ∀ T ∈ 𝓝[≠] (0 : 𝕜), ∃ C : Set E, IsCompact C ∧ ∀ y ∉ C, ∃ t ∈ T, t • y ∈ S := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 := one_pos.trans hc
  refine ⟨closedBall 0 1 ∩ {w : E | ‖c‖⁻¹ ≤ ‖w‖},
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm),
    fun w hw => norm_pos_iff.mp ((inv_pos.mpr hc0).trans_le hw.2), fun T hT => ?_⟩
  obtain ⟨U, hU, hUT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hT
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨closedBall 0 r⁻¹, isCompact_closedBall _ _, fun y hy => ?_⟩
  rw [mem_closedBall, dist_zero_right, not_le] at hy
  have hy0 := (inv_pos.mpr hr).trans hy
  obtain ⟨d, hd, hd1, hd2, -⟩ := rescale_to_shell hc one_pos (norm_pos_iff.mp hy0)
  have hd' : ‖d‖ < r := by
    rw [norm_smul] at hd1
    exact (mul_lt_mul_iff_left₀ hy0).mp (hd1.trans (by rwa [← inv_lt_iff_one_lt_mul₀' hr]))
  refine ⟨d, hUT ⟨hrU (mem_ball_zero_iff.mpr hd'), hd⟩, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    exact hd1.le
  · rwa [one_div] at hd2

end Scaling

open scoped Matrix

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

set_option maxHeartbeats 2000000 in
open HarmonicAnalysis.UnitConjugation AmbientExponentialProof CharZeroLocalField CartanExponentialProof Weighted.LocalExp
  GroupScheme.Lie in
/-- Exponential curves realizing the orbit slopes, and a compact shell for the rational
Lie algebra. Both constructions use the norm induced by a faithful representation. -/
theorem curves_shell (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] :
    (∀ u : Space G, ∃ curve : F → rationalPoints G, Tendsto curve (𝓝[≠] 0) (𝓝 1) ∧
      ∀ z : Space G, Tendsto (fun p : F × Space G => p.1⁻¹ • ((curve p.1)⁻¹ • p.2 - p.2))
        ((𝓝[≠] 0) ×ˢ 𝓝 z) (𝓝 ⁅z, u⁆)) ∧
    ∃ S : Set (Space G), IsCompact S ∧ (∀ w ∈ S, w ≠ 0) ∧
      ∀ T ∈ 𝓝[≠] (0 : F), ∃ C : Set (Space G), IsCompact C ∧ ∀ y ∉ C, ∃ t ∈ T, t • y ∈ S := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨n, ρ, hρ, hgen⟩ := exists_generating_representation G
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have hmono : Mono ρ.hom.hom := hρ.mono_overHom
  let d := ρ.kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hmono
  have hdi : Function.Injective d := kernelDifferential_injective ρ hmono
  let N0 : NormedAddCommGroup (Space G) :=
    NormedAddCommGroup.induced (Space G) (Matrix (Fin n) (Fin n) F) d hdi
  let M : MetricSpace (Space G) := N0.toMetricSpace.replaceTopology hde.eq_induced
  let NG : NormedAddCommGroup (Space G) :=
    { N0 with toMetricSpace := M, dist_eq := N0.dist_eq }
  let : NormedSpace F (Space G) := ⟨fun c v => by
    change ‖d (c • v)‖ ≤ ‖c‖ * ‖d v‖
    rw [map_smul]
    exact norm_smul_le c (d v)⟩
  let : IsUltrametricDist (Space G) := ⟨fun a b c => by
    change ‖d a - d c‖ ≤ max ‖d a - d b‖ ‖d b - d c‖
    simpa only [dist_eq_norm] using dist_triangle_max (d a) (d b) (d c)⟩
  -- the exponential chart
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hbd := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := exists_chart hgen hR hR1.le hbd hρ hp
  let ρ' : rationalPoints G →* Matrix (Fin n) (Fin n) F :=
    (Units.coeHom _).comp ρ.rationalMatrix
  let i : Space G →L[F] Matrix (Fin n) (Fin n) F := ⟨d, hde.continuous⟩
  have h0 : (0 : Space G) ∈ e.source := by
    rw [hsrc]
    change ‖d 0‖ < R
    rw [d.map_zero, norm_zero]
    exact hR
  have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
  have hrep : ∀ y ∈ e.source, ρ' (e y) = NormedSpace.exp (i y) := fun y hy => (he y hy).2
  have hact : ∀ (g : rationalPoints G) (y : Space G), i (g • y) = ρ' g * i y * ρ' g⁻¹ :=
    fun g y => WeylConcrete.kernelDifferential_smul ρ g y
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  have : ProperSpace (Space G) := FiniteDimensional.proper F _
  refine ⟨fun u => ⟨fun t => e (t • u), ?_, fun z => ?_⟩, shell (𝕜 := F)⟩
  · have ht : Tendsto (fun t : F => t • u) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : F => t • u) := continuous_id.smul continuous_const
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
    rw [← he0]
    exact (e.continuousAt h0).tendsto.comp ht
  · let D := LinearMap.toContinuousLinearMap (LieAlgebra.ad F (Space G) z)
    have hd : ∀ m, i (D m) = i z * i m - i m * i z := fun m =>
      ρ.kernelDifferential_commutator F z m
    have hder := WeylExpChart.hasStrictFDerivAt_orbit i ρ' e hde h0 hrep hact z D hd
    have hs := slope (𝕜 := F) (E := Space G) (D := D)
      (f := fun p => (e p.2)⁻¹ • p.1) z u hder (fun w => by simp [he0])
    exact hs

/-- Orthogonality to all infinitesimal orbit directions forces membership in the Cartan. -/
theorem phase_direction (P : Kernel G ψ) {z w : Space G} (hz : Regular G z)
    (hw : w ∉ Cartan G z) : ∃ u : Space G, ψ.complex (P.pairing.form ⁅z, u⁆ w) ≠ 1 := by
  obtain ⟨v, hv⟩ : ∃ v : Space G, P.pairing.form ⁅z, v⁆ w ≠ 0 := by
    by_contra! h
    apply hw
    apply LinearMap.mem_ker.mpr
    apply P.pairing.nonsingular.2
    intro v
    have hs := OrbitMeasuresProof.form_skew P.pairing hz v w
    rw [h] at hs
    exact neg_eq_zero.mp hs.symm
  obtain ⟨b, hb⟩ : ∃ b : F, ψ.complex b ≠ 1 := by
    by_contra! h
    exact ψ.complex_ne_one (AddChar.ext _ _ h)
  refine ⟨(b / P.pairing.form ⁅z, v⁆ w) • v, ?_⟩
  rwa [lie_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv]

omit [CharZero F] in
open HarmonicAnalysis.UnitConjugation in
theorem phase_lc (P : Kernel G ψ) :
    IsLocallyConstant (fun p : Space G × Space G => ψ.complex (P.pairing.form p.1 p.2)) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  exact (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric
    P.pairing.nonsingular).isLocallyConstant

omit [CharZero F] in
/-- An exact phase ratio, with a scalar transferred from the orbit to the difference. -/
theorem translate_phase (P : Kernel G ψ) {t : F} (ht : t ≠ 0) (g k : rationalPoints G)
    (z y : Space G) :
    ψ.complex (P.pairing.form z ((g * k) • y)) =
      ψ.complex (P.pairing.form (t⁻¹ • (g⁻¹ • z - z)) (k • (t • y))) *
        ψ.complex (P.pairing.form z (k • y)) := by
  have hk : k • (t • y) = t • (k • y) := (conjugation G k).map_smul t y
  have hi := P.pairing.invariant g (g⁻¹ • z) (k • y)
  rw [smul_inv_smul] at hi
  rw [hk, map_smul P.pairing.form, LinearMap.smul_apply,
    map_smul (P.pairing.form (g⁻¹ • z - z)) t, inv_smul_smul₀ ht,
    map_sub P.pairing.form, LinearMap.sub_apply, mul_smul, hi, ← AddChar.map_add_eq_mul,
    sub_add_cancel]

/-- Near a noncommuting pair, the same nontrivial multiplier works for all small
translations of the scaled vector and all small nonzero scale parameters. -/
theorem near_pair (P : Kernel G ψ) {z w : Space G} (hz : Regular G z)
    (hw : w ∉ Cartan G z) :
    ∃ A ∈ 𝓝 (z, w), ∃ U ∈ 𝓝 (1 : rationalPoints G),
      ∀ K : OpenSubgroup (rationalPoints G), (K : Set (rationalPoints G)) ⊆ U →
        ∀ᶠ t in 𝓝[≠] (0 : F), ∀ p ∈ A, ∀ y : Space G, t • y = p.2 →
          ∃ g ∈ K, ∃ c : ℂ, c ≠ 1 ∧ ∀ k ∈ K,
            ψ.complex (P.pairing.form p.1 ((g * k) • y)) =
              c * ψ.complex (P.pairing.form p.1 (k • y)) := by
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  obtain ⟨u, hu⟩ := phase_direction P hz hw
  obtain ⟨curve, hcurve, hlim⟩ := (curves_shell G).1 u
  let D : F × Space G → Space G := fun p => p.1⁻¹ • ((curve p.1)⁻¹ • p.2 - p.2)
  let l := ((𝓝[≠] (0 : F)) ×ˢ 𝓝 z) ×ˢ (𝓝 (1 : rationalPoints G) ×ˢ 𝓝 w)
  have hD : Tendsto (fun p => D p.1) l (𝓝 ⁅z, u⁆) := (hlim z).comp tendsto_fst
  have hkw : Tendsto (fun p : rationalPoints G × Space G => p.1 • p.2)
      (𝓝 (1 : rationalPoints G) ×ˢ 𝓝 w) (𝓝 w) := by
    rw [← nhds_prod_eq]
    simpa only [one_smul] using (continuous_smul.tendsto ((1 : rationalPoints G), w))
  have hp := (hD.prodMk_nhds (hkw.comp tendsto_snd)).eventually
    ((phase_lc P).eventually_eq (⁅z, u⁆, w))
  obtain ⟨B, hB, C, hC, hBC⟩ := Filter.mem_prod_iff.mp hp
  obtain ⟨T, hT, Z, hZ, hTZ⟩ := Filter.mem_prod_iff.mp hB
  obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp hC
  refine ⟨Z ×ˢ W, by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hZ hW, U, hU, fun K hK => ?_⟩
  filter_upwards [hT, self_mem_nhdsWithin, hcurve (K.isOpen.mem_nhds K.one_mem)] with t ht ht0 hcurvet
  rintro ⟨z', w'⟩ ⟨hz', hw'⟩ y hy
  change t • y = w' at hy
  subst w'
  refine ⟨curve t, hcurvet, _, hu, fun k hk => ?_⟩
  have hv : ψ.complex (P.pairing.form (D (t, z')) (k • (t • y))) =
      ψ.complex (P.pairing.form ⁅z, u⁆ w) :=
    @hBC ((t, z'), k, t • y) ⟨hTZ ⟨ht, hz'⟩, hUW ⟨hK hk, hw'⟩⟩
  exact (translate_phase P (show t ≠ 0 from ht0) (curve t) k z' y).trans
    (congrArg (fun a => a * ψ.complex (P.pairing.form z' (k • y))) hv)

omit [CharZero F] in
/-- At a nonzero Cartan vector the normalized orbit misses a whole neighborhood
for all sufficiently small scale parameters. -/
theorem misses_cartan (hG : IsConnectedReductive G) (x : Space G)
    {z w : Space G} (hz : Regular G z) (hw : w ∈ Cartan G z) (hw0 : w ≠ 0) :
    ∃ W ∈ 𝓝 w, ∀ᶠ t in 𝓝[≠] (0 : F), ∀ g : rationalPoints G, t • (g • x) ∉ W := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  obtain ⟨n, σ, hi⟩ := Lie.exists_injective_kernelDifferential (G := G)
  obtain ⟨i, hi', hne⟩ : ∃ i < n, tangentCoefficients σ w i ≠ 0 := by
    by_contra! h
    exact hw0 (CartanProper.eq_zero_of_coeff hG hz σ hi hw h)
  let b : Space G → F := fun v => tangentCoefficients σ v i
  have hb : Continuous b := (continuous_apply i).comp (continuous_tangentCoefficients σ)
  have ht : Tendsto (fun t : F => t ^ (n - i) * b x) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : F => t ^ (n - i) * b x) :=
      (continuous_id.pow _).mul continuous_const
    exact tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa only [zero_pow (Nat.sub_pos_of_lt hi').ne', zero_mul] using hc.tendsto 0)
  obtain ⟨A, B, hA, hB, ha, hb', hAB⟩ := t2_separation (show b w ≠ 0 from hne)
  refine ⟨b ⁻¹' A, (hA.preimage hb).mem_nhds ha, ?_⟩
  filter_upwards [ht (hB.mem_nhds hb'), self_mem_nhdsWithin] with t ht' ht0 g hg
  have h : b (t • g • x) = t ^ (n - i) * b x := by
    unfold b
    rw [CartanProper.tangentCoefficients_smul_scalar σ (show t ≠ 0 from ht0),
      tangentCoefficients_smul]
  exact Set.disjoint_left.mp hAB hg (by rw [h]; exact ht')

set_option maxHeartbeats 800000 in
/-- Uniform cancellation criterion for the phase. For arguments in a compact regular
set, outside a compact part of the orbit a left translation of a fixed compact open
subgroup multiplies the phase by a nontrivial constant. -/
theorem uniform_shift (hG : IsConnectedReductive G) (P : Kernel G ψ) (x : Space G)
    {L : Set (Space G)} (hL : IsCompact L) (hreg : ∀ z ∈ L, Regular G z) :
    ∃ K : OpenSubgroup (rationalPoints G), IsCompact (K : Set (rationalPoints G)) ∧
      ∃ C : Set (Space G), IsCompact C ∧ ∀ z ∈ L, ∀ y ∈ MulAction.orbit (rationalPoints G) x,
        y ∉ C → ∃ g ∈ K, ∃ c : ℂ, c ≠ 1 ∧ ∀ k ∈ K,
          ψ.complex (P.pairing.form z ((g * k) • y)) = c * ψ.complex (P.pairing.form z (k • y)) := by
  obtain ⟨S, hS, hS0, hs⟩ := (curves_shell G).2
  let good : Set (Space G × Space G) → Prop := fun A =>
    ∃ U ∈ 𝓝 (1 : rationalPoints G), ∀ K : OpenSubgroup (rationalPoints G), (K : Set (rationalPoints G)) ⊆ U →
      ∀ᶠ t in 𝓝[≠] (0 : F), ∀ p ∈ A, ∀ y ∈ MulAction.orbit (rationalPoints G) x, t • y = p.2 →
        ∃ g ∈ K, ∃ c : ℂ, c ≠ 1 ∧ ∀ k ∈ K,
          ψ.complex (P.pairing.form p.1 ((g * k) • y)) = c * ψ.complex (P.pairing.form p.1 (k • y))
  have hg : good (L ×ˢ S) := by
    refine (hL.prod hS).induction_on (p := good) ?_ ?_ ?_ ?_
    · exact ⟨univ, univ_mem, fun _ _ => Eventually.of_forall fun _ _ h => h.elim⟩
    · rintro A B hAB ⟨U, hU, hu⟩
      exact ⟨U, hU, fun K hK => (hu K hK).mono fun _ h p hp => h p (hAB hp)⟩
    · rintro A B ⟨U, hU, hu⟩ ⟨V, hV, hv⟩
      refine ⟨U ∩ V, inter_mem hU hV, fun K hK => ?_⟩
      filter_upwards [hu K (hK.trans inter_subset_left), hv K (hK.trans inter_subset_right)]
        with t ha hb p hp
      exact hp.elim (ha p) (hb p)
    · rintro ⟨z, w⟩ ⟨hz, hw⟩
      by_cases hc : w ∈ Cartan G z
      · obtain ⟨W, hW, hw'⟩ := misses_cartan hG x (hreg z hz) hc (hS0 w hw)
        refine ⟨Prod.snd ⁻¹' W, mem_nhdsWithin_of_mem_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds hW), univ, univ_mem, fun K _ => ?_⟩
        filter_upwards [hw'] with t ht p hp y hy hty
        obtain ⟨a, rfl⟩ := hy
        exact False.elim (ht a (hty.symm ▸ (show p.2 ∈ W from hp)))
      · obtain ⟨A, hA, U, hU, hu⟩ := near_pair P (hreg z hz) hc
        refine ⟨A, mem_nhdsWithin_of_mem_nhds hA, U, hU, fun K hK => ?_⟩
        exact (hu K hK).mono fun t ht p hp y _ => ht p hp y
  obtain ⟨U, hU, hu⟩ := hg
  obtain ⟨K, hK, hKU⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (rationalPoints G)).mp (Langlands.BruhatTits.rationalPoint_isLocallyProfinite F G)).2 U hU
  obtain ⟨C, hC, hc⟩ := hs _ (hu K hKU)
  refine ⟨K, hK, C, hC, fun z hz y hy hyC => ?_⟩
  obtain ⟨t, ht, hty⟩ := hc y hyC
  exact ht (z, t • y) ⟨hz, hty⟩ y hy rfl

end Langlands.Endoscopy.LieKernel.OrbitPhase
