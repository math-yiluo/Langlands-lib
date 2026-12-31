import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionEmbedding
import Langlands.Stabilization.Local.TwistedIwasawaProof
import Langlands.Representation.Aubert.General.CorrectedOrbitJacquet

/-! # Integrating covariant functions in ordinary and twisted coordinates -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Pointwise NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TemperedInduction
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

private theorem integrate_three {A B C Y : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace Y]
    {da : Measure A} {db : Measure B} {dc : Measure C} {dy : Measure Y}
    [SFinite da] [SFinite db] [SFinite dc] {p : A × (B × C) → Y}
    (hp : MeasurePreserving p (da.prod (db.prod dc)) dy) {f : Y → ℂ} (hf : Integrable f dy) :
    (∫ y, f y ∂dy) = ∫ k, ∫ m, ∫ a, f (p (m, a, k)) ∂db ∂da ∂dc := by
  have h := hp.comp (measurePreserving_prodAssoc da db dc)
  have hi := h.integrable_comp_of_integrable hf
  have he := integral_map h.measurable.aemeasurable
    (show AEStronglyMeasurable f _ from h.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [h.map_eq] at he
  refine he.trans ((integral_prod_symm _ hi).trans ?_)
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with k hk
  exact integral_prod _ hk

private theorem scale_integral {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (du : Measure H) [du.IsHaarMeasure] [du.Regular] (a : H ≃ₜ* H) (f : H → ℂ)
    (hf : Continuous f) :
    (∫ u, f (a u) * (mulEquivHaarChar a : ℂ) ∂du) = ∫ u, f u ∂du := by
  rw [integral_mul_const, ← integral_map (show Measurable a from a.continuous.measurable).aemeasurable
      hf.aestronglyMeasurable, mul_comm, ← Complex.real_smul, ← NNReal.smul_def,
      ← integral_smul_nnreal_measure, mulEquivHaarChar_smul_map]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "α₀" => rationalPoints.mapEquiv X.α

private theorem ordinary_preserving :
    MeasurePreserving (fun q : M₀ × (L.L.chart.U × L.L.chart.K) =>
      L.L.chart.i q.1 * L.L.chart.uk q.2)
      (M.D.dg.prod (L.L.chart.du.prod L.L.chart.dk)) X.D.dg := by
  have : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.L.chart.K := IsEmbedding.subtypeVal.secondCountableTopology
  have huk : Continuous L.L.chart.uk := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  exact ⟨((L.L.chart.i.continuous.comp continuous_fst).mul (huk.comp continuous_snd)).measurable,
    L.measures.iwasawa.symm⟩

/-- The product of the parabolic image and the compact subgroup is closed and
has full measure by the chart formula. -/
private theorem decompose (x : G₀) :
    ∃ (m : M₀) (a : L.L.chart.U) (k : L.L.chart.K), x = L.L.chart.i m * a.val * k.val := by
  let D := isSemidirectDecomposition_pointImage L.L.incl L.L.levi L.L.radical
    L.L.parabolic.isClosedSubgroup L.L.unipotent L.L.decomposition
  let S := (pointImage L.L.incl : Set G₀) * (L.L.chart.K : Set G₀)
  have hc : IsClosed S := (isClosed_pointImage L.L.incl L.L.parabolic.isClosedSubgroup
    ).mul_right_of_isCompact L.L.chart.compact
  have hx : x ∈ S := by
    by_contra hn
    have hp := hc.isOpen_compl.measure_pos X.D.dg ⟨x, hn⟩
    have hw := ordinary_preserving L
    rw [← hw.map_eq, Measure.map_apply hw.measurable hc.measurableSet.compl] at hp
    apply hp.ne'
    refine (congrArg (M.D.dg.prod (L.L.chart.du.prod L.L.chart.dk)) ?_).trans measure_empty
    apply Set.eq_empty_of_forall_notMem
    intro q hq
    have hm : L.L.chart.i q.1 ∈ pointImage L.L.incl := by
      rw [L.L.points]; exact D.levi_le ⟨q.1, rfl⟩
    have hu : q.2.1.val ∈ pointImage L.L.incl := by
      apply D.unipotent_le
      exact (le_of_eq L.L.range : L.L.chart.U ≤ _) q.2.1.property
    exact hq ⟨_, (pointImage L.L.incl).mul_mem hm hu, _, q.2.2.property, mul_assoc _ _ _⟩
  obtain ⟨p, hp, k, hk, rfl⟩ := hx
  obtain ⟨m, hm⟩ := (D.projection ⟨p, hp⟩).property
  have hu : (L.L.chart.i m)⁻¹ * p ∈ L.L.chart.U := by
    rw [L.L.range, L.L.points, hm]
    exact D.projection_inv_mul_mem ⟨p, hp⟩
  exact ⟨m, ⟨_, hu⟩, ⟨k, hk⟩, congrArg (· * k) (mul_inv_cancel_left _ _).symm⟩

private theorem right_radical : L.L.chart.du.IsMulRightInvariant := by
  have : NonarchimedeanGroup G₀ := openBasis X
  have : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  have : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  have h : Jacquet.Localization.IsLimitOfCompactSubgroups L.L.chart.U := by
    rw [L.L.range]
    exact isLimitOfCompactSubgroups_pointImage_radical L.L.incl L.L.radical
      L.L.parabolic.isClosedSubgroup L.L.unipotent.1
  exact (Haar.compactOpenCoverUnimodularity
    (CorrectedFiltration.exists_compactOpen_mem_of_isLimitOfCompactSubgroups _ h)).1 _

private def mass (C : G₀ → ℂ) (x : G₀) : ℂ :=
  ∫ m : M₀, ∫ u : L.L.chart.U, C (u.val * (L.L.chart.i m * x)) ∂L.L.chart.du ∂M.D.dg

private theorem mass_eq (C : G₀ → ℂ) (hC : ∀ x (k : L.L.chart.K), C (x * k.val) = C x)
    (x : G₀) : mass L C x = mass L C 1 := by
  have : L.L.chart.du.IsMulRightInvariant := right_radical L
  have : M.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.rationalHaar_isMulRightInvariant M.D.reductive M.D.dg
  obtain ⟨n, a, k, rfl⟩ := decompose L x
  unfold mass
  conv_rhs => rw [← integral_mul_right_eq_self _ n]
  apply integral_congr_ae
  refine Eventually.of_forall fun m => ?_
  dsimp only
  conv_rhs => rw [← integral_mul_right_eq_self _ (ordinaryAd L (m * n) a)]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [Subgroup.coe_mul, mul_one, mul_assoc u.val (ordinaryAd L (m * n) a).val, ordinaryAd_mul,
    ← mul_assoc _ _ k.val, ← mul_assoc _ _ k.val, hC, ← mul_assoc (L.L.chart.i m), map_mul]

/-- A common integral formula for ordinary and twisted coordinates. In both
cases the radical action has exactly the Haar character carried by the pairing. -/
theorem integrate_chart [LocallyCompactSpace L.L.chart.U]
    (C : G₀ → ℂ) (hc : Continuous C) (hC : ∀ x (k : L.L.chart.K), C (x * k.val) = C x)
    (φ : G₀ → ℂ) (hi : Integrable (fun x => C x * φ x) X.D.dg)
    (ψ : L.L.chart.K → ℂ) (p : M₀ × (L.L.chart.U × L.L.chart.K) → G₀)
    (hp : MeasurePreserving p (M.D.dg.prod (L.L.chart.du.prod L.L.chart.dk)) X.D.dg)
    (a : M₀ → (L.L.chart.U ≃ₜ* L.L.chart.U)) (z : L.L.chart.K → G₀)
    (he : ∀ m u k, p (m, u, k) = (a m u).val * (L.L.chart.i m * z k))
    (hφ : ∀ m u k, φ (p (m, u, k)) = (mulEquivHaarChar (a m) : ℂ) * ψ k) :
    (∫ x, C x * φ x ∂X.D.dg) = ∫ k, mass L C 1 * ψ k ∂L.L.chart.dk := by
  have : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology L.L.chart.K := IsEmbedding.subtypeVal.secondCountableTopology
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  rw [integrate_three hp hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [← mass_eq L C hC (z k), mass, ← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun m => ?_
  dsimp only
  let f := fun u : L.L.chart.U => C (u.val * (L.L.chart.i m * z k))
  have hf : Continuous f := hc.comp (continuous_subtype_val.mul continuous_const)
  refine Eq.trans ?_ (congrArg (· * ψ k) (scale_integral L.L.chart.du (a m) f hf))
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only [f]
  rw [hφ, he, mul_assoc]

variable [CharZero F]

/-- The two covariance laws and the two Iwasawa maps give equal cutoff integrals. -/
theorem compare_integrals (C : G₀ → ℂ) (hc : Continuous C)
    (hC : ∀ x (k : L.L.chart.K), C (x * k.val) = C x) (φ χ : G₀ → ℂ)
    (hi : Integrable (fun x => C x * φ x) X.D.dg) (hj : Integrable (fun x => C x * χ x) X.D.dg)
    (d : G₀)
    (hφ : ∀ m (u : L.L.chart.U) (k : L.L.chart.K),
      φ (L.L.chart.i m * (u.val * k.val)) =
        ((L.L.chart.root m / L.L.chart.root 1 : ℝ≥0) : ℂ) ^ 2 * φ k.val)
    (hχ : ∀ m (u : L.L.chart.U) (k : L.L.chart.K),
      χ (L.L.chart.j m * α₀ (u.val * k.val) * d⁻¹) = (L.L.chart.root m : ℂ) ^ 2 * φ k.val) :
    (∫ x, C x * χ x ∂X.D.dg) = ∫ x, C x * φ x ∂X.D.dg := by
  have : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  have : X.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.rationalHaar_isMulRightInvariant X.D.reductive X.D.dg
  let p := fun q : M₀ × (L.L.chart.U × L.L.chart.K) =>
    L.L.chart.j q.1 * α₀ (L.L.chart.uk q.2) * d⁻¹
  have hp : MeasurePreserving p (M.D.dg.prod (L.L.chart.du.prod L.L.chart.dk)) X.D.dg := by
    have hw := (TwistedIwasawa.twistedIwasawa X).2.2 L 1
    simp only [inv_one, one_mul] at hw
    exact (measurePreserving_mul_right X.D.dg d⁻¹).comp hw
  let ψ : L.L.chart.K → ℂ := fun k => φ k.val
  refine (integrate_chart L C hc hC χ hj ψ p hp L.L.chart.adU
    (fun k => L.L.z * α₀ k.val * d⁻¹) ?_ ?_).trans
    (integrate_chart L C hc hC φ hi ψ _ (ordinary_preserving L) (ordinaryAd L)
      (fun k => k.val) ?_ ?_).symm
  · intro m u k
    have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j m) u.val
    rw [← L.L.chart.restrict] at h
    change L.L.chart.j m * α₀ u.val = (L.L.chart.adU m u).val * L.L.chart.j m at h
    change L.L.chart.j m * α₀ (u.val * k.val) * d⁻¹ = _
    rw [map_mul, ← mul_assoc, h, L.L.origin]
    simp only [mul_assoc]
  · intro m u k
    rw [char_adU]
    rw [NNReal.coe_pow, Complex.ofReal_pow]
    exact hχ m u k
  · intro m u k
    change L.L.chart.i m * (u.val * k.val) = _
    rw [← mul_assoc, ← ordinaryAd_mul, mul_assoc]
  · intro m u k
    rw [char_ordinaryAd]
    rw [NNReal.coe_pow, Complex.ofReal_pow]
    exact hφ m u k

end Langlands.Stabilization.Local.WeightedPadic.TemperedInduction
