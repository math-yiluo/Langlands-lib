import Langlands.Covering.CentralCoverIntertwiningCompactProfiles
import Langlands.Covering.CentralCoverIntertwiningInvarianceGrowth
import Langlands.Covering.CentralCoverIntertwiningLeviTesting
import Langlands.Covering.CentralCoverIntertwiningSmoothSlices
import Langlands.Covering.CentralCoverLocalEnvelopingIntegration
import Langlands.Covering.CentralCoverParabolicLeviRestriction
import Langlands.Covering.CentralCoverParabolicFixedProfileFiniteness
import Langlands.Global.AdelicIntertwiningUniformCenterIdealProof

/-! One central ideal annihilates the regular covering intertwining operators. -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth

/-- A continuous local lift of infinite points to a covering realizes each
archimedean slice after translation from the given base point. -/
private theorem coverChart_slice_eventuallyEq
    {F : Type u} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] {B : Type w} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (π : B →* AdelicGroupPoints F H) {k : InfiniteAdelicGroupPoints F H → B}
    {m : InfiniteAdelicGroupPoints F H} (hk : ContinuousAt k m)
    (hproj : ∀ᶠ s in 𝓝 m, π (k s) = ofInfinite F H s) {f : B → ℂ}
    {g : InfinitePlotSmoothFunctions F H} (hg : IsArchimedeanSlice π f (k m) g.val) :
    (fun s => f (k s)) =ᶠ[𝓝 m] (plotSmoothLeftTranslation F H m⁻¹ g).val := by
  have h₀ : π (k m) = ofInfinite F H m :=
    (show (fun s => π (k s)) =ᶠ[𝓝 m] fun s => ofInfinite F H s from hproj).eq_of_nhds
  have hcont : ContinuousAt (fun s => (k m)⁻¹ * k s) m := continuousAt_const.mul hk
  have ht : Tendsto (fun s => (k m)⁻¹ * k s) (𝓝 m) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto
  filter_upwards [hproj, ht.eventually hg] with s hs h
  have hp : π ((k m)⁻¹ * k s) = ofInfinite F H (m⁻¹ * s) := by
    rw [map_mul, map_inv, h₀, hs, map_mul, map_inv]
  simpa only [mul_inv_cancel_left, plotSmoothLeftTranslation_apply] using h _ hp

private theorem exists_coverPullbackChart
    {F : Type u} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] {E : Type v} [Group E] [TopologicalSpace E]
    (π : E →* AdelicGroupPoints F G) (q : H ⟶ G)
    (O : Set (InfiniteAdelicGroupPoints F H))
    (b : InfiniteAdelicGroupPoints F H → E) (hb : ContinuousOn b O)
    (hbp : ∀ s ∈ O, π (b s) = map F H G q (ofInfinite F H s)) :
    let j := (map F H G q).toMonoidHom
    ∃ B : InfiniteAdelicGroupPoints F H → CoverPullback π j, ContinuousOn B O ∧
      ∀ s ∈ O, coverPullbackProjection π j (B s) = ofInfinite F H s ∧
        coverPullbackToAmbient π j (B s) = b s := by
  classical
  intro j
  let B (s : InfiniteAdelicGroupPoints F H) : CoverPullback π j :=
    if hs : s ∈ O then ⟨(b s, ofInfinite F H s), hbp s hs⟩ else 1
  have hB (s : InfiniteAdelicGroupPoints F H) (hs : s ∈ O) :
      B s = ⟨(b s, ofInfinite F H s), hbp s hs⟩ := by simp [B, hs]
  refine ⟨B, ?_, fun s hs => by rw [hB s hs]; exact ⟨rfl, rfl⟩⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : O.domRestrict B = fun s : O => (⟨(b s, ofInfinite F H s), hbp s s.property⟩ : CoverPullback π j) :=
    funext fun s => hB s s.property
  change Continuous (O.domRestrict B)
  rw [he]
  exact ((continuousOn_iff_continuous_domRestrict.mp hb).prodMk
    ((ofInfinite F H).continuous.comp continuous_subtype_val)).subtype_mk _

/-- A common cofinite central annihilator for the untwisted covering intertwining
operators in their regular convergence region. -/
def CoverIntertwiningUniformCenterIdealStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsRationalLeviSubgroup l' → IsIso (subgroupMultiplication l' iV) → l' ≫ π' = 𝟙 M' →
    IsWeylConjugation p l q l' w c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E)
      (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N)),
      0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
    IsMaximalCompactSubgroup F G K →
    IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    ∃ (R : ℝ) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) ∧
      ∀ lam, r.IsRegularParameter hA hT R lam →
        IsCoverCenterAnnihilated hsmooth hcalc (π := π) J
          (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam)

set_option maxHeartbeats 5500000 in
theorem coverIntertwiningUniformCenterIdeal : CoverIntertwiningUniformCenterIdealStatement.{u,v} := by
  classical
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV l' _ π' w c
    hG hU hq hV hl' hmul hproj hw E _ _ _ π σ jU jV hπ hσ hjU hjV
    K hK hK' N d rho hN hrho hsmooth hcalc φ hmax hφ
  let hp := r.isCompatible.parabolic
  let hl := r.isCompatible.levi
  let : LocallyOfFiniteType P.X.hom := IsClosedSubgroup.locallyOfFiniteType (j := p) hp.isClosedSubgroup
  let : LocallyOfFiniteType Q.X.hom := IsClosedSubgroup.locallyOfFiniteType (j := q) hq.isClosedSubgroup
  let : IsClosedImmersion iU.hom.hom.left := hU.1.isClosedSubgroup
  let : IsAffine U.X.left := isAffine_of_isAffineHom iU.hom.hom.left
  let hM := hl'.isConnectedReductive
  let : IsAffine M'.X.left := hM.affineScheme
  let : Smooth M'.X.hom := hM.smooth
  obtain ⟨dM, hsM⟩ := hM.exists_smoothOfRelativeDimension
  let hcM := adelicDifferentialCommutator_of_smooth F M' hsM
  let H := InfiniteAdelicGroupPoints F M'
  let ZG := AdelicEnvelopingCenter F G hsmooth
  let ZM := AdelicEnvelopingCenter F M' hsM
  let : IsIso c := hw.isIso
  let hlP : IsRationalLeviSubgroup (c ≫ l) := hl.iso_comp (asIso c)
  let iP := (c ≫ l) ≫ p
  let iQ := l' ≫ q
  let : IsClosedImmersion iQ.hom.hom.left := hl'.isClosedSubgroup.comp hq.isClosedSubgroup
  let jP := (map F M' G iP).toMonoidHom
  let jQ := (map F M' G iQ).toMonoidHom
  let pP := coverPullbackProjection π jP
  let pQ := coverPullbackProjection π jQ
  let hcoverP := coverPullback iP hπ
  let hcoverQ := coverPullback iQ hπ
  have hφP : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU (c ≫ l) jU) φ := by
    have hLevi : parabolicLeviRationalImage F p (c ≫ l) ≤ parabolicLeviRationalImage F p l := by
      intro y hy
      obtain ⟨m, hm⟩ := hy
      refine ⟨M'.affinePointsTarget c (CommAlgCat.of F F) m, ?_⟩
      change map F M G (l ≫ p) (rational F M (M'.affinePointsTarget c (CommAlgCat.of F F) m)) = y
      rw [← map_rational_eq_rational, ← map_comp_apply_of_hom, ← Category.assoc]
      exact hm
    have hIncl : parabolicCoverSubgroup σ iU (c ≫ l) jU ≤ parabolicCoverSubgroup σ iU l jU :=
      sup_le_sup le_rfl (Subgroup.map_mono (fun _ hx => hLevi hx))
    exact fun x hx => hφ.1 x (hIncl hx)
  obtain ⟨J, hJ, hJφ⟩ := hφ.2.2.2.1
  obtain ⟨L, hL, hφL⟩ := hφ.2.1.2.2
  let f : coverSmoothLevel π L := ⟨φ, hφ.2.1.1, hφ.2.1.2.1, hφL⟩
  have hfJ (z : ZG) (hz : z ∈ J) :
      coverEnvelopingValue hcalc (isSmoothFunction_of_coverSmoothLevel hL f) z.val = 0 := by
    funext y
    obtain ⟨g, hg⟩ := f.property.2.1 y
    rw [coverEnvelopingValue_of_slice hcalc hπ _ _ hg]
    exact hJφ z hz y g hg
  obtain ⟨I, hI, hRestrP⟩ := coverParabolicLeviRestriction hπ hσ iU (c ≫ l) hjU hsmooth hsM hcalc hcM rho
    hG hp hU hlP (hlP.isIso_subgroupMultiplication_of_radical hU) hN J hJ
  let inc := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  let lift := jV.comp inc
  have hlift : IsUnipotentLift π σ _ lift :=
    ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift (inc x),
      fun x hx => hjV.rational (inc x) hx⟩
  obtain ⟨qCenter, -, hCompare⟩ := coverLeviCenterComparison F G Q M' V q iV l' hG hq hV hl' hmul
    d dM hsmooth hsM hcalc E π hπ lift hlift.continuous hlift.lift
  let χP (m : H) := parameterPower F P (-halfModulusParameter F P) (map F M' P (c ≫ l) (ofInfinite F M' m))
  let χQ (m : H) := parameterPower F Q (halfModulusParameter F Q) (map F M' Q l' (ofInfinite F M' m))
  let χQinv (m : H) := parameterPower F Q (-halfModulusParameter F Q) (map F M' Q l' (ofInfinite F M' m))
  have hχP : χP ∈ InfinitePlotSmoothFunctions F M' :=
    parameterPower_map_ofInfinite_mem_infinitePlotSmoothFunctions (c ≫ l) _
  have hχQ : χQ ∈ InfinitePlotSmoothFunctions F M' :=
    parameterPower_map_ofInfinite_mem_infinitePlotSmoothFunctions l' _
  have hχQinv : χQinv ∈ InfinitePlotSmoothFunctions F M' :=
    parameterPower_map_ofInfinite_mem_infinitePlotSmoothFunctions l' _
  obtain ⟨θP, hθP⟩ := exists_centerShift_plotSmoothMultiplication F M' hsM hcM χP hχP
    (parameterPower_map_ofInfinite_mul (c ≫ l) _) (by simp only [χP, map_one, parameterPower_at_one])
  obtain ⟨θQ, hθQ⟩ := exists_centerShift_plotSmoothMultiplication F M' hsM hcM χQ hχQ
    (parameterPower_map_ofInfinite_mul l' _) (by simp only [χQ, map_one, parameterPower_at_one])
  let TQ := plotSmoothMultiplication F M' χQ hχQ
  let TQinv := plotSmoothMultiplication F M' χQinv hχQinv
  have hQcancel (g : InfinitePlotSmoothFunctions F M') : TQ (TQinv g) = g := by
    apply Subtype.ext
    funext m
    change χQ m * (χQinv m * g.val m) = g.val m
    rw [← mul_assoc, show χQinv m = (χQ m)⁻¹ from parameterPower_neg _ _,
      mul_inv_cancel₀ (parameterPower_ne_zero _ _), one_mul]
  let centerMap := θP.comp (θQ.comp qCenter)
  let J' := I.comap centerMap.toRingHom
  have hJ' : Module.Finite ℂ (ZG ⧸ J'.restrictScalars ℂ) := by
    let : Module.Finite ℂ (ZM ⧸ I) :=
      (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ I)).mp hI
    exact (Module.Finite.equiv_iff (Submodule.Quotient.restrictScalarsEquiv ℂ _)).mpr
      (Langlands.Algebra.quotientFinite_comap centerMap I)
  have hφU (n : parabolicUnipotentImage F p iU) (e : E) : φ (jU n * e) = φ e :=
    hφ.1 _ (Subgroup.mem_sup_left ⟨n, rfl⟩) e
  obtain ⟨ψ, hψP, hψGrowth, hψ⟩ := exists_moderateGrowth_normMajorant hπ.surjective hφ.2.2.2.2 hφ.1
  rw [map_parabolicCoverSubgroup iU l hσ hjU] at hψP
  obtain ⟨R, hR⟩ := coverIntertwiningIntegralMajorant (iU := iU) (l' := l') (c := c)
    r hA hT w hK hσ hlift rho hN hrho hG hU hq hV hmul hw ψ hψP hψGrowth
  obtain ⟨R', hR'⟩ := coverIntertwiningSmoothSlices F G P M U Q M' V A p iU l a r hA hT q iV l'
    π' w c hG hU hq hV hmul hw E π σ jU jV hπ hσ hjU hjV K hK hK' rho hN hrho hsmooth hcalc φ hmax hφ
  obtain ⟨⟨L', hL', _, hFixed⟩, -⟩ := coverIntertwiningCompactProfiles iU l iV π' w c hK hK' σ jV hπ
    hmax φ hφ.2.1
  let leviPoint (m : H) := map F M' G iQ (ofInfinite F M' m)
  have hLeviPoint : Continuous leviPoint := (map F M' G iQ).continuous.comp (ofInfinite F M').continuous
  obtain ⟨chart, hOne, hchart⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  let O := leviPoint ⁻¹' chart.target
  have hO : IsOpen O := chart.open_target.preimage hLeviPoint
  have hOneO : (1 : H) ∈ O := by
    have ht := chart.map_source hOne
    change chart 1 ∈ chart.target at ht
    rw [← congrFun hchart 1, map_one] at ht
    simpa only [O, mem_preimage, leviPoint, map_one] using ht
  let b (m : H) := chart.symm (leviPoint m)
  have hb : ContinuousOn b O := chart.symm.continuousOn.comp hLeviPoint.continuousOn (fun _ hm => hm)
  have hbp (m : H) (hm : m ∈ O) : π (b m) = leviPoint m := by
    rw [congrFun hchart, chart.right_inv hm]
  have hb₁ : b 1 = 1 := by
    change chart.symm (leviPoint 1) = 1
    rw [show leviPoint 1 = 1 by simp only [leviPoint, map_one], ← π.map_one,
      congrFun hchart, chart.left_inv hOne]
  let wi := σ (rationalInnerPoint F G w)
  let bP (m : H) := wi⁻¹ * b m * wi
  have hbP : ContinuousOn bP O := (continuousOn_const.mul hb).mul continuousOn_const
  have hbPp (m : H) (hm : m ∈ O) : π (bP m) = map F M' G iP (ofInfinite F M' m) := by
    simp only [bP, wi, map_mul, map_inv, hσ (rationalInnerPoint F G w), hbp m hm, leviPoint, iP, iQ,
      map_comp_eq_map_map]
    exact (hw.adelic_comp_eq (ofInfinite F M' m)).symm
  obtain ⟨BP, hBP, hBPval⟩ := exists_coverPullbackChart π iP O bP hbP hbPp
  obtain ⟨BQ, hBQ, hBQval⟩ := exists_coverPullbackChart π iQ O b hb hbp
  have hBQ₁ : BQ 1 = 1 := by
    apply Subtype.ext
    exact Prod.ext ((hBQval 1 hOneO).2.trans hb₁) ((hBQval 1 hOneO).1.trans (map_one _))
  refine ⟨max R R', J', hJ', fun lam hreg => ?_⟩
  have hreg₁ : r.IsRegularParameter hA hT R lam :=
    fun α hα => (le_max_left R R').trans_lt (hreg α hα)
  have hreg₂ : r.IsRegularParameter hA hT R' lam :=
    fun α hα => (le_max_right R R').trans_lt (hreg α hα)
  obtain ⟨D, B, hD, hB, hB₀, hbd⟩ := hR lam hreg₁
  obtain ⟨hInt, hCont, hSlice⟩ := hR' lam hreg₂
  let W (y : E) := adelicHeight F G rho (π y) ^ D
  have hW : Continuous W := ((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous).rpow_const
    (fun _ => Or.inr hD)
  let op := intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam
  let g : coverSmoothLevel π L' := ⟨op, hCont, hSlice, hFixed lam⟩
  have hg := isSmoothFunction_of_coverSmoothLevel hL' g
  have hOpInv := coverIntertwiningOperator_leftInvariant iU l iV l' π' w c hK hK' σ jV hπ hσ hjU hjV
    hU hl hV hw hφ.1 lam
  intro z hz e a ha
  let y := θQ (qCenter z)
  have hy : θP y ∈ I := hz
  let gQ := coverPullbackRestriction (π := π) iQ e op
  obtain ⟨_, _, hRestQ⟩ := coverPullbackRestriction_smooth (π := π) iQ hsmooth hsM hcalc hcM hπ e L' hL'
  obtain ⟨_, hgQ, hDer⟩ := hRestQ g
  obtain ⟨sQ, hsQ⟩ := hgQ.2.1 1
  let Qnorm := TQinv sQ
  let Jnorm := coverIntertwiningLeviIntegrand iU l iV w c hK (π := π) σ jV φ lam b e
  let scalar := hK'.heightPower (-weylParameter l c π' lam) (π e)
  let Vₐ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
  let Γ := intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)
  let measure := intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
  have hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iV ≫ q)
  let : IsClosed (Vₐ : Set (AdelicGroupPoints F G)) := hClosed
  let : LocallyCompactSpace Vₐ := hClosed.locallyCompactSpace
  let : PolishSpace Vₐ := hClosed.polishSpace
  let : SFinite measure := by
    unfold measure intertwiningMeasure AdelicSubgroupPoints.normalizedHaarMeasure
      LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  let haarM : Measure H := (Measure.haar : Measure H).inv
  have : haarM.IsMulRightInvariant := by dsimp only [haarM]; infer_instance
  have : IsFiniteMeasureOnCompacts haarM := by dsimp only [haarM]; infer_instance
  have : haarM.IsOpenPosMeasure := by dsimp only [haarM]; infer_instance
  have : SFinite haarM := by dsimp only [haarM, Measure.inv]; infer_instance
  have hQgerm : (fun m => op (b m * e)) =ᶠ[𝓝 (1 : H)] sQ.val := by
    have hQg := coverChart_slice_eventuallyEq pQ (hBQ.continuousAt (hO.mem_nhds hOneO))
      (Eventually.mono (hO.mem_nhds hOneO) fun m hm => (hBQval m hm).1)
      (show IsArchimedeanSlice pQ gQ (BQ 1) sQ.val from hBQ₁.symm ▸ hsQ)
    filter_upwards [hQg, hO.mem_nhds hOneO] with m hm hmO
    change op (coverPullbackToAmbient π jQ (BQ m) * e) =
      (plotSmoothLeftTranslation F M' (1 : H)⁻¹ sQ).val m at hm
    rw [show coverPullbackToAmbient π jQ (BQ m) = b m from (hBQval m hmO).2] at hm
    simpa only [inv_one, plotSmoothLeftTranslation_apply, one_mul] using hm
  let O' := interior {m : H | m ∈ O ∧ op (b m * e) = sQ.val m}
  have hO' : IsOpen O' := isOpen_interior
  have hOneO' : (1 : H) ∈ O' :=
    mem_interior_iff_mem_nhds.mpr (Eventually.and (hO.mem_nhds hOneO) hQgerm)
  have hSub : O' ⊆ O := fun _ hm => (interior_subset hm).1
  have hRepQ (m : H) (hm : m ∈ O') : op (b m * e) = sQ.val m := (interior_subset hm).2
  have hQzero : (plotSmoothCenterAction F M' hsM hcM y Qnorm).val 1 = 0 := by
    apply coverLocalEnvelopingIntegration hsM hcM haarM (LeftCosetSpace Γ) measure y.val O' hO'
      Qnorm (fun t m => scalar * Jnorm m t) ?_ ?_ ?_ 1 hOneO'
    · intro m hm
      have hh := (coverIntertwiningNormalizedLevi iU l iV l' π' w c hK hK' jV hπ hσ hjU hjV
        hG hp hU hl hq hV hl' hw hproj φ hφ.2.1.1 hφU lam (ofInfinite F M' m) (b m) (hbp m (hSub hm)) e).1
      change χQinv m * op (b m * e) = scalar * (∫ t, Jnorm m t ∂measure) at hh
      rw [integral_const_mul, ← hh, hRepQ m hm]
      rfl
    · intro t m hm
      let x := wi⁻¹ * lift (Quotient.out t) * e
      obtain ⟨_, _, _, hgP, hkP⟩ := hRestrP x L hL f hφP hφ.2.2.2.2 hfJ
      obtain ⟨sP, hsP⟩ := hgP.2.1 (BP m)
      let gLeft := plotSmoothLeftTranslation F M' m⁻¹ sP
      let Pnorm := plotSmoothMultiplication F M' χP hχP gLeft
      let coeff := scalar * hK.heightPower lam (π x)
      refine ⟨coeff • Pnorm, ?_, ?_⟩
      · have hPgerm := coverChart_slice_eventuallyEq pP (hBP.continuousAt (hO.mem_nhds (hSub hm)))
          (Eventually.mono (hO.mem_nhds (hSub hm)) fun s hs => (hBPval s hs).1) hsP
        filter_upwards [hPgerm, hO.mem_nhds (hSub hm)] with m' hm' hm'O
        have he : φ (bP m' * x) = gLeft.val m' := by
          change φ (coverPullbackToAmbient π jP (BP m') * x) = gLeft.val m' at hm'
          rwa [(hBPval m' hm'O).2] at hm'
        change scalar * ((χP m' * φ (bP m' * x)) * hK.heightPower lam (π x)) =
          coeff * (χP m' * gLeft.val m')
        rw [he]
        dsimp only [coeff]
        ring
      · have hLeftZero : (plotSmoothCenterAction F M' hsM hcM (θP y) gLeft).val m = 0 := by
          change (plotSmoothEnvelopingAction F M' hsM hcM (θP y).val
            (plotSmoothLeftTranslation F M' m⁻¹ sP)).val m = 0
          rw [plotSmoothEnvelopingAction_leftTranslation]
          change (plotSmoothEnvelopingAction F M' hsM hcM (θP y).val sP).val (m⁻¹ * m) = 0
          rw [inv_mul_cancel, ← coverEnvelopingValue_of_slice hcM hcoverP hgP _ hsP]
          exact congrFun (hkP _ hy) (BP m)
        change (plotSmoothCenterAction F M' hsM hcM y (coeff • Pnorm)).val m = 0
        rw [map_smul, hθP]
        change coeff * (χP m * (plotSmoothCenterAction F M' hsM hcM (θP y) gLeft).val m) = 0
        rw [hLeftZero, mul_zero, mul_zero]
    · intro τ hτ
      have hi := coverIntertwiningLeviTesting iU l iV l' π' w c hK hK' σ jV hπ hσ hjU hjV
        hG hp hU hl hq hV hl' hw hproj φ hφ.2.1.1 hφU lam e O hO b hb hbp haarM τ.val.val
        (continuous_of_mem_infinitePlotSmoothFunctions hsM τ.val.property) τ.property (hτ.trans hSub)
        B W hB hW (fun m _ => hInt (b m * e)) (fun t m _ => hbd φ hψ t (b m * e))
      convert hi.const_mul scalar using 1
      funext t
      change (scalar * Jnorm t.1 t.2) * τ.val.val t.1 = scalar * (Jnorm t.1 t.2 * τ.val.val t.1)
      exact mul_assoc _ _ _
  have hRawZero : (plotSmoothCenterAction F M' hsM hcM (qCenter z) sQ).val 1 = 0 := by
    have he := congrArg (fun s : InfinitePlotSmoothFunctions F M' => s.val 1)
      (hθQ (qCenter z) Qnorm)
    change (plotSmoothCenterAction F M' hsM hcM (qCenter z) (TQ (TQinv sQ))).val 1 =
      χQ 1 * (plotSmoothCenterAction F M' hsM hcM y Qnorm).val 1 at he
    rw [hQcancel, hQzero, mul_zero] at he
    exact he
  have hVinv (n : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))) (u : E) :
      (fun x => op (x * e)) (lift n * u) = op (u * e) := by
    change op ((lift n * u) * e) = op (u * e)
    rw [mul_assoc]
    exact hOpInv _ (Subgroup.mem_sup_left ⟨inc n, rfl⟩) _
  have hAt := hCompare (fun x => op (x * e)) (hg.rightTranslate hπ e) hVinv z
  have hzQ : coverEnvelopingValue hcM hgQ (qCenter z).val 1 = 0 := by
    rw [coverEnvelopingValue_of_slice hcM hcoverQ hgQ _ hsQ]
    exact hRawZero
  rw [hDer, map_one] at hzQ
  change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val a).val 1 = 0
  have hTranslate := coverEnvelopingValue_rightTranslate_center hcalc hG hπ hg z e 1
  rw [one_mul] at hTranslate
  rw [← coverEnvelopingValue_of_slice hcalc hπ hg _ ha, ← hTranslate, ← hAt]
  exact hzQ

end Langlands.Covering.CentralCover
