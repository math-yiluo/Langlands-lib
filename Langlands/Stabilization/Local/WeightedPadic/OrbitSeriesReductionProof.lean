import Langlands.Stabilization.Local.WeightedPadic.OrbitSeriesReduction
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbitTwist
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof
import Langlands.LinearAlgebra.GMFamilySplittingMeasures
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Weighted descent and Fourier expansion on virtual inducing orbits -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

universe u v r

namespace OrbitSource

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

private theorem phase_zero (x : Λ) : phase x 0 = 1 := by
  change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = _
  simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

private theorem phase_smooth (x : Λ) : TorusSmooth (phase x) := by
  intro n e
  simp only [phase_mk, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h : ContDiff ℝ ∞ (fun s : Fin n → ℝ => ∑ i, s i * e i x) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).mul contDiff_const
  have hc : ContDiff ℝ ∞ (fun s : Fin n → ℝ => ((∑ i, s i * e i x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h
  exact (hc.mul contDiff_const).cexp

private theorem analysis (hΛ : FullLattice Λ) (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] (K : RealTorus Λ → ℂ) (hK : TorusSmooth K) :
    RapidlyDecreasing (torusCoefficient σ K) ∧
    (Summable fun y => ‖torusCoefficient σ K y‖) ∧
    ∀ ν, K ν = ∑' y, torusCoefficient σ K y * phase y ν := by
  obtain ⟨hs, ha, _⟩ := fourierSeries Λ hΛ σ
  obtain ⟨hr, hi⟩ := ha K hK
  refine ⟨hr, ?_, fun ν => ?_⟩
  · simpa only [phase_zero, one_mul] using ((hs _ hr).1 0).norm
  · simpa only [series, mul_comm] using (congrFun hi ν).symm

private theorem finite_heights {T A : Type} [Group T] [TopologicalSpace T] [AddCommGroup A]
    (D : HeightChart T A) (f : SchwartzBruhat T) :
    (D.height '' tsupport (f : T → ℂ)).Finite := by
  let K := tsupport (f : T → ℂ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (SchwartzBruhat.hasCompactSupport f)
  have h : IsLocallyConstant D.height := D.loc.comp (D.origin + ·)
  rw [← Set.range_domRestrict]
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro k
  exact (continuous_subtype_val.continuousAt (x := k)).eventually (h.eventually_eq k)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}

/-- Fixed central points of the larger group lift to fixed central points in the Levi. -/
private theorem admissible (L : SourceLevi X M) (hX : UnitaryCharacter X)
    (hM : AdmissibleCharacter M) : AdmissibleCharacter X := by
  refine ⟨hX, ?_⟩
  intro z hz hfix
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F X.G L.L.reductive L.L.P L.L.incl
    L.L.parabolic.isClosedSubgroup).mp L.L.parabolic
  obtain ⟨ψ, _, hp⟩ := L.L.rational.exists_centralCocharacter_of_dynamicParabolic
    L.L.reductive χ ⟨L.L.parabolic.isClosedSubgroup.mono_overHom, hχ⟩
  have hc := L.L.rational.centralizer_eq_of_dynamicParabolic L.L.reductive ψ hp
  have hmem : z ∈ (SubgroupFunctor.range (L.L.levi ≫ L.L.incl)).carrier (Over.mk (𝟙 _)) := by
    rw [← hc]
    exact SubgroupFunctor.le_def.mp (center_le_dynamicCentralizer _) _
      ((rationalCenterComparison F X.G L.L.reductive).ge hz)
  obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hmem
  have he : L.L.chart.i m = z := by rw [L.L.points]; exact hm
  have hmc : m ∈ Subgroup.center (rationalPoints M.G) := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply L.L.chart.inj
    rw [map_mul, map_mul, he, Subgroup.mem_center_iff.mp hz]
  have hmf : rationalPoints.mapEquiv M.α m = m := by
    apply L.L.chart.inj
    apply mul_right_cancel (b := L.L.z)
    have hr := L.L.chart.right 1 m
    change L.L.chart.j (1 * rationalPoints.mapEquiv M.α m) =
      L.L.chart.j 1 * rationalPoints.mapEquiv X.α (L.L.chart.i m) at hr
    rw [one_mul, L.L.origin, L.L.origin, map_one, one_mul, he, hfix] at hr
    rw [he, hr, Subgroup.mem_center_iff.mp hz]
  have hv := hM.2 m hmc hmf
  rw [L.measures.character] at hv
  rw [← he]
  exact hv

variable {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
  {O : InducedOrbit.{v,0,0} Λ (traceSpan.{u} M e)}
  (U : OrbitSource e O) (G : DescentGeometry C U.Q U.d)
  {f : SchwartzBruhat (rationalPoints X.G)} (H : G.FaceData.{u} f)
  (Z : ↥(leviSpaces R G.a))

/-- The difference of points with the same two projections lies in both
relative summands of the determinant. -/
private theorem transverse (hZ : G.factor Z ≠ 0) :
    Function.Injective fun y => (O.q y, U.other G Z y) := by
  have hb := centralSpace_le_of_isLeviSpace C.A.flat
  have hL := CentreReduction.central_le_of_mem_leviSpaces (hb.trans G.le) Z.property
  have hd : dDescent b (centralSpace R) G.a Z.val ≠ 0 := by
    intro h
    apply hZ
    rw [DescentGeometry.factor, h, Complex.ofReal_zero]
  have hdis : Disjoint (G.a ⊓ bᗮ) (G.a ⊓ Z.valᗮ) :=
    ((measureFactor_ne_zero_iff (inf_le_inf_left _ (Submodule.orthogonal_le hb))
      (inf_le_inf_left _ (Submodule.orthogonal_le hL))).mp hd).1
  intro y y' h
  let x := y - y'
  have hq : projectLinear U.Q U.d e x = 0 := by
    dsimp only [x]
    rw [← U.projection, map_sub, sub_eq_zero]
    exact congrArg Prod.fst h
  have hq' : U.other G Z x = 0 := by
    dsimp only [x]
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.snd h
  have h₁ : (G.A.realize x.val).val ∈ bᗮ := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
    apply Subtype.ext
    rw [← G.project, hq, AddSubgroup.coe_zero, map_zero]
  have h₂ : (G.A.realize x.val).val ∈ Z.valᗮ := by
    have hr := ((G.piece Z).system.relative x).mpr hq'
    rw [(G.piece Z).realize] at hr
    have hle : Z.val ≤ centralSpace (leviRoots R (G.piece Z).S) := by
      rw [← (G.piece Z).space]
      exact inf_le_right
    exact Submodule.orthogonal_le hle hr.2
  have he := Submodule.disjoint_def.mp hdis _
    (show (G.A.realize x.val).val ∈ G.a ⊓ bᗮ from ⟨(G.A.realize x.val).property, h₁⟩)
    ⟨(G.A.realize x.val).property, h₂⟩
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply G.A.realize.injective
  rw [AddSubgroup.coe_zero, map_zero]
  exact Subtype.ext he

private theorem smooth
    (laws : RationalChambers.CharacterLaws.{u,0,0} (G.piece Z).inner U.d (H.family Z)) :
    TorusSmooth (U.term G H Z) := by
  intro n p
  unfold term DescentGeometry.FaceData.value
  exact (phase_smooth U.y n p).mul (ContDiff.sum fun i _ =>
    contDiff_const.mul ((laws.1 (U.τ i) (H.test Z)).1 n p))

/-- Multiplication by the common phase translates every coefficient by the
same lattice vector. The integral uses the phase on the left in `rationalCoefficient`. -/
private theorem coefficient (σ : Measure (RealTorus O.lattice))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (laws : RationalChambers.CharacterLaws.{u,0,0} (G.piece Z).inner U.d (H.family Z))
    (y : O.lattice) :
    torusCoefficient σ (U.term G H Z) y = ∑ i, U.c i *
      rationalCoefficient U.d σ (H.family Z) (U.τ i) (U.d.symm (y - U.y)) (H.test Z) := by
  let x := U.d.symm (y - U.y)
  have hphase (t : RealTorus O.lattice) : phase (-y) t * phase U.y t = phase (-U.d x) t := by
    rw [phase_sub_height, show U.d x = y - U.y from U.d.apply_symm_apply _, neg_sub]
  let g := fun i (t : RealTorus O.lattice) =>
    U.c i * (phase (-U.d x) t * H.value (U.τ i) Z t)
  have hg (i) (_ : i ∈ Finset.univ) : Integrable (g i) σ :=
    (((laws.2.2 σ (U.τ i) (H.test Z)).2.2.2 x).1).const_mul (U.c i)
  have he (t : RealTorus O.lattice) :
      U.term G H Z t * phase (-y) t = ∑ i, g i t := by
    rw [term, mul_comm, ← mul_assoc, hphase, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  unfold torusCoefficient
  simp_rw [he]
  rw [integral_finsetSum _ hg]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_const_mul (U.c i) (fun t => phase (-U.d x) t * H.value (U.τ i) Z t)

/-- One finite set of projected heights works for all summands because they
use the same face test. -/
private theorem projected (σ : Measure (RealTorus O.lattice))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (laws : RationalChambers.CharacterLaws.{u,0,0} (G.piece Z).inner U.d (H.family Z)) :
    (U.other G Z '' Function.support (torusCoefficient σ (U.term G H Z))).Finite := by
  let D := Weighted.twistedHeight (G.piece Z).Y.α
  let S := D.height '' tsupport (H.test Z : rationalPoints (G.piece Z).Y.G → ℂ)
  let z := D.height (G.piece Z).inner.L.z
  have hS : S.Finite := finite_heights D (H.test Z)
  apply (hS.image (fun t => t - z + U.other G Z U.y)).subset
  rintro _ ⟨y, hy, rfl⟩
  let x := U.d.symm (y - U.y)
  let t := Weighted.leviHeight (G.piece Z).inner.L x
  refine ⟨t, ?_, ?_⟩
  · by_contra ht
    have hz : D.compactCut (HeightChart.point t) (H.test Z) = 0 := by
      apply Subtype.ext
      funext g
      rw [HeightChart.compactCut_apply]
      change HeightChart.point t (D.height g) * H.test Z g = 0
      by_cases h : H.test Z g = 0
      · exact mul_eq_zero_of_right _ h
      · have hne : D.height g ≠ t := fun he => ht ⟨g, subset_tsupport _ h, he⟩
        rw [HeightChart.point, ite_eq_right hne, zero_mul]
    apply hy
    rw [U.coefficient G H Z σ laws]
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    change rationalCoefficient U.d σ (H.family Z) (U.τ i) x (H.test Z) = 0
    have hc := ((laws.2.2 σ (U.τ i) (H.test Z)).2.2.2 x).2 (HeightChart.point t)
    have hpt : HeightChart.point t (Weighted.leviHeight (G.piece Z).inner.L x) = 1 := by
      change HeightChart.point t t = 1
      simp [HeightChart.point]
    rw [hz, hpt, one_mul] at hc
    rw [← hc]
    simp [rationalCoefficient, heightCoefficient]
  · change (U.other G Z (y - U.y) + z) - z + U.other G Z U.y = U.other G Z y
    rw [add_sub_cancel_right, map_sub, sub_add_cancel]

variable [CharZero F] in
/-- Descent for each summand, transported to the trace span at parameter zero. -/
private theorem expansion (desc : RationalDescentStatement.{u,v,0,r})
    (hΛ : FullLattice Λ) (hX : AdmissibleCharacter X)
    (J : RationalFamily.{u} X M Λ) (hJ : C.IsWeightedFamily J)
    (w : traceSpan.{u} M e →ₗ[ℂ] Distribution (rationalPoints X.G))
    (hw : ∀ τ s, w (traceVector e τ s) = J τ s) (ν : RealTorus O.lattice) :
    w (O.induce ν) f = ∑ Z, G.factor Z * U.term G H Z ν := by
  have hdesc := (desc G hΛ O.full hX.1).2.2
  have hrep (i : Fin U.n) : ∃ π : TemperedOmega.{u} M,
      (traceVector e π 0).val = BaseChange.twistedDistribution M.D.dg ((U.action i).ρ ν)
        ((U.action i).admissible ν) ((U.action i).origin ν) ∧
      J π 0 f = ∑ Z, G.factor Z * H.value (U.τ i) Z ν := by
    obtain ⟨R₀, hr, hi⟩ := U.induces i
    obtain ⟨⟨π, hπ⟩, hs⟩ := hdesc (U.τ i) R₀ (U.action i) hr hi
    refine ⟨π ν, ?_, (hs π hπ J hJ f H).2 ν⟩
    exact (TraceOrbitReduction.traceAt_zero e (π ν)).trans (hπ ν)
  choose π hπ hs using hrep
  have hv : O.induce ν = phase U.y ν • ∑ i, U.c i • traceVector e (π i) 0 := by
    apply Subtype.ext
    rw [U.formula]
    simp only [Submodule.coe_smul, Submodule.coe_sum, hπ]
  rw [hv, map_smul, map_sum]
  simp only [map_smul, hw, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, hs,
    term, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro Z _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Reindex the faces by a finite ordinal. The finite windows are the exact
images of the supports, including for terms of weight zero. -/
private theorem packageSeries (a : traceSpan.{u} M e → ℂ)
    (c : ↥(leviSpaces R G.a) → O.lattice → ℂ)
    (hs : ∀ Z, Summable fun y => ‖c Z y‖)
    (hp : ∀ Z, (U.other G Z '' Function.support (c Z)).Finite)
    (he : ∀ ν, a (O.induce ν) = ∑ Z, G.factor Z * ∑' y, c Z y * phase y ν) :
    Nonempty (O.DescentSeries a) := by
  let Faces := ↥(leviSpaces R G.a)
  let p : Fin (Fintype.card Faces) ≃ Faces := (Fintype.equivFin Faces).symm
  refine ⟨{
    n := Fintype.card Faces
    B := fun i => ↥(Weighted.HeightImage (G.piece (p i)).Y.α)
    groups := fun i => inferInstanceAs (AddCommGroup (Weighted.HeightImage (G.piece (p i)).Y.α))
    other := fun i => U.other G (p i)
    d := fun i => G.factor (p i)
    c := fun i => c (p i)
    window := fun i => (hp (p i)).toFinset
    summable := fun i => hs (p i)
    expansion := fun ν => (he ν).trans (p.sum_comp
      (fun Z => G.factor Z * ∑' y, c Z y * phase y ν)).symm
    support := fun i y _ hy => (hp (p i)).mem_toFinset.mpr ⟨y, hy, rfl⟩
    transverse := fun i hi => U.transverse G (p i) hi }⟩

end OrbitSource

/-- Rational descent and the Fourier laws for the weighted characters on
the faces imply the virtual orbit expansion. -/
theorem orbitSeries_of_rationalDescent : OrbitSeriesReductionStatement.{u,v,r} := by
  intro desc weighted F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R b C O U G hΛ hX _ J hJ w hw f
  have facts (H : G.FaceData.{u} f) (σ : Measure (RealTorus O.lattice))
      [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] :
      let c := fun Z => torusCoefficient σ (U.term G H Z)
      (∀ Z, TorusSmooth (U.term G H Z) ∧ RapidlyDecreasing (c Z) ∧
        Summable fun y => ‖c Z y‖) ∧
      (∀ Z, (U.other G Z '' Function.support (c Z)).Finite) ∧
      ∀ ν, w (O.induce ν) f = ∑ Z, G.factor Z * ∑' y, c Z y * phase y ν := by
    have laws (Z : ↥(leviSpaces R G.a)) :=
      (weighted (G.piece Z).system O.full
        (OrbitSource.admissible (G.piece Z).inner (G.piece Z).unitary U.character)).2.2
        (H.family Z) (H.weighted Z)
    have sm (Z) := U.smooth G H Z (laws Z)
    have ha (Z) := OrbitSource.analysis O.full σ (U.term G H Z) (sm Z)
    refine ⟨fun Z => ⟨sm Z, (ha Z).1, (ha Z).2.1⟩,
      fun Z => U.projected G H Z σ (laws Z), ?_⟩
    intro ν
    rw [U.expansion G H desc hΛ hX J hJ w hw ν]
    exact Finset.sum_congr rfl fun Z _ => congrArg (G.factor Z * ·) ((ha Z).2.2 ν)
  constructor
  · obtain ⟨H⟩ := (desc G hΛ O.full hX.1).1 f
    obtain ⟨σ, ⟨hσ, hprob⟩, _⟩ := (spectralMeasure O.lattice O.full).2.2.1
    obtain ⟨hs, hp, he⟩ := facts H σ
    exact U.packageSeries G (fun x => w x f) (fun Z => torusCoefficient σ (U.term G H Z))
      (fun Z => (hs Z).2.2) hp he
  · intro H σ _ _
    obtain ⟨hs, hp, he⟩ := facts H σ
    exact ⟨hs, fun Z hZ => ⟨hp Z, U.transverse G Z hZ⟩,
      fun ν => ⟨U.expansion G H desc hΛ hX J hJ w hw ν, he ν⟩⟩

end Langlands.Stabilization.Local.WeightedPadic
