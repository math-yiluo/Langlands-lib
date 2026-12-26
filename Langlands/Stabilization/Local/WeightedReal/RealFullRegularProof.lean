import Langlands.Stabilization.Local.WeightedReal.RealFullRegular
import Langlands.Stabilization.Local.WeightedReal.RealFullLimitProof
import Langlands.Stabilization.Local.WeightedReal.RealUnitWeightProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Reductive.RationalPointDensityProof
import Langlands.GroupScheme.InnerAutomorphismHom
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The regular full-Levi limit by central translation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter TopologicalSpace
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Analysis Langlands.GMFamily
open Langlands.QuotientIntegration Langlands.AlgebraicGeometry.PointTopology
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer
open scoped CategoryTheory.MonObj Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (R : Finset E)

private lemma relative_mass :
    (volume : Measure (relativeSpace R (centralSpace R))).real Set.univ = 1 := by
  let F := ↥(relativeSpace R (centralSpace R))
  have he (x : F) : x = 0 := by
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (x.property.2 x.val x.property.1)
  have : Subsingleton F := ⟨fun x y => (he x).trans (he y).symm⟩
  let b := stdOrthonormalBasis ℝ F
  have : IsEmpty (Fin (Module.finrank ℝ F)) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  change (volume : Measure F).real Set.univ = _
  rw [Measure.real, ← b.measurePreserving_repr_symm.map_eq, Measure.map_apply
    b.measurePreserving_repr_symm.measurable MeasurableSet.univ, Set.preimage_univ,
    volume_euclideanSpace_eq_dirac]
  simp

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (D : SourceData θ) (N : ArchIntegrals.Neutral D) (p : Regular θ)
  (X : RealJData (fullLeviChart D) R (centralSpace R))

omit [MeasurableSpace E] [BorelSpace E] [IsAffineHom G.X.hom] in
private lemma full_stabilizer :
    (fullLeviChart D).stabilizer (X.C p.val) = neutralPoints (N.model p).i := by
  refine Eq.trans ?_ (fullLeviStabilizer D N p)
  exact congrArg (fun H => Subgroup.map (rationalPoints.map (fullLeviChart D).j) H)
    (neutralPoints_eq_of_isRepresentedBy (X.C p.val).represents (N.model p).represents)

omit [MeasurableSpace E] [BorelSpace E] [IsAffineHom G.X.hom] in
private lemma haar_pullback
    (m : OrbitMeasure D.dg ((fullLeviChart D).stabilizer (X.C p.val))) :
    ∃ (dh : Measure (X.neutral p.val)) (hdh : dh.IsHaarMeasure),
      letI := hdh
      dh.map (X.measures p.val).e = m.dh ∧ ((X.measures p.val).orbit D.dg dh).ν = m.ν := by
  let := rationalPoint_locallyCompactSpace ℝ G
  let e := (X.measures p.val).e
  let dh := m.dh.map e.symm
  let : dh.IsHaarMeasure := e.symm.isHaarMeasure_map m.dh
  have hmap : dh.map e = m.dh := by
    unfold dh
    rw [Measure.map_map (show Measurable e from e.continuous.measurable)
      (show Measurable e.symm from e.symm.continuous.measurable),
      show (e ∘ e.symm) = id from funext e.apply_symm_apply, Measure.map_id]
  refine ⟨dh, inferInstance, hmap, ?_⟩
  apply IsCompatible.unique m.closed _ m.compat
  have h := ((X.measures p.val).orbit D.dg dh).compat
  have he := ((X.measures p.val).transport D.dg dh).trans hmap
  simpa only [he] using h

omit [IsAffineHom G.X.hom] in
private lemma same_integral {H K J : Subgroup (rationalPoints G)} (h : H = J) (k : K = J)
    (m : OrbitMeasure D.dg J) (f : LeftQuotient H → ℂ) (g : LeftQuotient K → ℂ)
    (he : ∀ x, f (Quotient.mk _ x) = g (Quotient.mk _ x)) :
    (∫ q, f q ∂(h.symm ▸ m : OrbitMeasure D.dg H).ν) =
      ∫ q, g q ∂(k.symm ▸ m : OrbitMeasure D.dg K).ν := by
  subst H K
  apply integral_congr_ae
  exact Eventually.of_forall fun q => Quotient.inductionOn q he

omit [MeasurableSpace E] [BorelSpace E] [IsAffineHom G.X.hom] in
private lemma central_inner (H : centralSpace R) : (G.innerIso (X.exp H)).hom = 𝟙 G := by
  have := D.reductive.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℝ _ G.X.hom
  apply Grp.hom_ext
  apply hom_ext_of_denseRationalPoints (reductiveRationalPointDensity ℝ G D.reductive)
  intro x
  rw [Grp.id_hom_hom, Category.comp_id, comp_innerIso_hom,
    FiniteOrderStableTorusReduction.constantPoint_base]
  change X.exp H * x * (X.exp H)⁻¹ = x
  rw [← X.central, mul_inv_cancel_right]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma central_root_invariant (H : centralSpace R) :
    realDiscriminantRoot θ (X.exp H * p.val) = realDiscriminantRoot θ p.val := by
  have e : (adjointAt θ (X.exp H * p.val)).hom = (adjointAt θ p.val).hom := by
    rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom,
      central_inner R D X H, Category.comp_id]
  unfold realDiscriminantRoot adjointDifferential
  rw [e]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)] (k : ArchIntegrals.SourceConverges D V)
  (dh : Measure (X.neutral p.val)) [dh.IsHaarMeasure]
  (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G))

private lemma zero_source
    (h : (fullLeviChart D).stabilizer (X.C p.val) = neutralPoints (N.model p).i)
    (hν : ((X.measures p.val).orbit D.dg dh).ν =
      (h.symm ▸ N.measure p : OrbitMeasure D.dg ((fullLeviChart D).stabilizer (X.C p.val))).ν) :
    X.mwSum D.ω p.val D.dg dh f 0 = ArchIntegrals.source D N V k p f := by
  obtain ⟨he, hi⟩ := realFullLimit G θ D E R X p.val
  obtain ⟨he', hu⟩ := (realUnitWeight G θ D N p).2
  have ht := hu V k E R X.A volume f
  rw [relative_mass, Complex.ofReal_one, one_mul] at ht
  rw [(hi V D.ω D.dg dh f).2.1, ← ht, equisingularJ, equisingularJ, hν, fullLeviMeasure]
  congr 1
  apply same_integral D h (fullLeviStabilizer D N p) (N.measure p)
  intro x
  unfold equisingularDensity weightedOrbit
  have ht' : (fullLeviChart D).stabilizer (X.C p.val) =
      (fullLeviChart D).stabilizer (regularCentralizer D N p) :=
    h.trans (fullLeviStabilizer D N p).symm
  split
  · rename_i hω
    rw [dite_eq_left (ht' ▸ hω)]
    rfl
  · rename_i hω
    rw [dite_eq_right (ht' ▸ hω)]
    rfl

variable [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]

private def centralTranslate (H : centralSpace R) :
    ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) :=
  ⟨fun x => f.val (X.exp H * x),
    f.property.1.comp (contMDiff_const.mul contMDiff_id),
    f.property.2.comp_homeomorph (Homeomorph.mulLeft (X.exp H))⟩

omit [IsAffineHom G.X.hom] in
private lemma full_point (x : rationalPoints G) : (fullLeviChart D).point x = x := by
  change rationalPoints.map (𝟙 G) x * 1 = x
  simp only [mul_one, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

private lemma sum_translate (H : centralSpace R) :
    X.mwSum D.ω p.val D.dg dh f H =
      X.mwSum D.ω p.val D.dg dh (centralTranslate R D X f H) 0 := by
  classical
  unfold RealJData.mwSum RealJData.perturbationSum
  apply Finset.sum_congr rfl
  intro L _
  have hL : L.val = centralSpace R := by
    obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp L.property
    rw [← hQ]
    apply inf_eq_left.mpr
    exact le_iInf₂ fun α hα => iInf₂_le α (Finset.mem_filter.mp hα).1
  have hc (Y : centralSpace R) :
      leviCorrection R (centralSpace R) L.val ((X.correction p.val).mwFamily Y) = 1 := by
    rw [hL]
    apply leviCorrection_initial
    simp [RealCorrection.mwFamily, correctionFamily, restrictedRoots]
  rw [hc, hc, RealJData.perturbedJ, RealJData.perturbedJ, full_point, full_point,
    X.exp_zero, one_mul, central_root_invariant]
  have hd : X.density D.ω p.val f.val H L =
      X.density D.ω p.val (centralTranslate R D X f H).val 0 L := by
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      unfold RealJData.density weightedOrbit
      split
      · change (D.ω x : ℂ) * f.val ((rationalTwist θ).conj x
          ((fullLeviChart D).point (X.exp H * p.val))) * _ =
          (D.ω x : ℂ) * f.val (X.exp H * (rationalTwist θ).conj x
            ((fullLeviChart D).point (X.exp 0 * p.val))) * _
        rw [full_point, full_point, X.exp_zero, one_mul, X.conj_exp_mul]
      · rfl
  rw [hd, one_mul, one_mul]

omit [MeasurableSpace E] [BorelSpace E] [IsAffineHom G.X.hom] in
private lemma translation_bound :
    ∃ (g : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (B : ℝ),
      ∀ᶠ H in 𝓝 (0 : centralSpace R), ∀ x,
        ‖f.val (X.exp H * x)‖ ≤ ‖g.val x‖ * B := by
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space ℝ G
  let _ : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace ℝ G
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints G) 𝓘(ℝ, V)
  let u : centralSpace R × rationalPoints G → rationalPoints G :=
    fun z => (X.exp z.1)⁻¹ * z.2
  have hu : Continuous u := (X.continuous_exp.comp continuous_fst).inv.mul continuous_snd
  have hf : IsCompact (tsupport f.val) := f.property.2
  have hK := ((isCompact_closedBall (0 : centralSpace R) 1).prod hf).image hu
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨b, hb, hz, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, V)
    (n := ⊤) hK.isClosed hKL
  let g : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) :=
    ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp b.contMDiff,
      HasCompactSupport.of_support_subset_isCompact hL (by
        intro x hx
        by_contra hxl
        exact hx (by simp only [hz x hxl, Complex.ofReal_zero]))⟩
  obtain ⟨B, hB⟩ := hf.exists_bound_of_continuousOn f.property.1.continuous.continuousOn
  refine ⟨g, max B 0, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : centralSpace R) zero_lt_one] with H hH
  intro x
  by_cases hx : X.exp H * x ∈ tsupport f.val
  · have hbx : b x = 1 := hb.self_of_nhdsSet x
      ⟨(H, X.exp H * x), ⟨hH, hx⟩, inv_mul_cancel_left _ _⟩
    change _ ≤ ‖(b x : ℂ)‖ * _
    rw [hbx, Complex.ofReal_one, norm_one, one_mul]
    exact (hB _ hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact mul_nonneg (norm_nonneg _) (le_max_right _ _)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma translated_source_tendsto :
    Tendsto (fun H => ArchIntegrals.source D N V k p (centralTranslate R D X f H))
      (𝓝 0) (𝓝 (ArchIntegrals.source D N V k p f)) := by
  let w := weightedOrbit (rationalTwist θ) p.val le_rfl D.ω
  let a := (targetRoot p : ℂ) * ArchIntegrals.index D N p
  let F := fun H => w (centralTranslate R D X f H).val
  change Tendsto (fun H => a * (∫ q, F H q ∂(D.orbit p).ν))
    (𝓝 0) (𝓝 (a * (∫ q, w f.val q ∂(D.orbit p).ν)))
  obtain ⟨g, B, hb⟩ := translation_bound R D X f
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun q => ‖w g.val q‖ * B)
    (Eventually.of_forall fun H => (k p (centralTranslate R D X f H)).aestronglyMeasurable)
    ?_ ((k p g).norm.mul_const B) ?_
  · filter_upwards [hb] with H hH
    refine Eventually.of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | _ x =>
      dsimp only [F, w, weightedOrbit]
      split
      · let y := (rationalTwist θ).conj x p.val
        change ‖(D.ω x : ℂ) * f.val (X.exp H * y)‖ ≤ ‖(D.ω x : ℂ) * g.val y‖ * B
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hH y) (norm_nonneg _)
      · simp
  · refine Eventually.of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | _ x =>
      dsimp only [F, w, weightedOrbit]
      split
      · let y := (rationalTwist θ).conj x p.val
        change Tendsto (fun H => (D.ω x : ℂ) * f.val (X.exp H * y))
          (𝓝 0) (𝓝 ((D.ω x : ℂ) * f.val y))
        have hxy : Continuous (fun H => X.exp H * y) := X.continuous_exp.mul continuous_const
        have ht := (f.property.1.continuous.comp hxy).tendsto 0
        apply Tendsto.const_mul
        simpa only [Function.comp_def, X.exp_zero, one_mul] using ht
      · exact tendsto_const_nhds

theorem realFullRegular : RealFullRegularStatement := by
  intro G _ _ _ θ D N p E _ _ _ _ _ R X
  have h := full_stabilizer R D N p X
  refine ⟨h, ?_⟩
  intro m
  obtain ⟨dh, hdh, hm, hν⟩ := haar_pullback R D p X m
  refine ⟨dh, hdh, hm, ?_⟩
  intro V _ _ _ _ k f I l
  have hsum (H : centralSpace R) : X.mwSum D.ω p.val D.dg dh f H =
      ArchIntegrals.source D N V k p (centralTranslate R D X f H) := by
    rw [sum_translate R D p X dh f H]
    exact zero_source R D N p X k dh _ h hν
  have ht : Tendsto (X.mwSum D.ω p.val D.dg dh f) l (𝓝 I) := by
    rw [funext hsum]
    exact (translated_source_tendsto R D N p X k f).mono_left nhdsWithin_le_nhds
  obtain ⟨_, hu⟩ := realFullLimit G θ D E R X p.val
  obtain ⟨ha, _, he, hl⟩ := hu V D.ω D.dg dh f
  obtain ⟨hi, hj⟩ := hl I ht
  exact ⟨ht, ha ▸ ht, hj.trans hi.symm, he.symm.trans (hj.trans hi.symm)⟩

end Langlands.Stabilization.Local.WeightedReal
