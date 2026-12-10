import Langlands.Covering.CentralCoverIntertwiningIntegralMajorant
import Langlands.Covering.CentralCoverInducedConvolutionReduction
import Langlands.Covering.CentralCoverParabolicConvolution
import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances

/-! Right convolution commutes with the absolutely convergent covering intertwining
integral. The inducing convolution equations yield smooth archimedean slices. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator innerAdelicPoint
  InfinitePlotSmoothFunctions)

section Convolution

variable {F : Type u} [Field F] [NumberField F]
  {G P U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
  (j : V ⟶ G) [IsClosedImmersion j.hom.hom.left]
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}
  (hπ : IsFiniteCentralCovering π)

local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
local notation "Γ" => intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
local notation "μ" => intertwiningMeasure F p iU j (innerAdelicPoint F G w)
local notation "I" => intertwiningIntegrand hK π σ iU j jV w
local notation "J" => intertwiningIntegral hK π σ iU j jV w

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- A compact-uniform majorant permits right convolution to pass under the
covering intertwining integral. -/
theorem coverIntertwiningIntegral_convolution
    {φ : E → ℂ} (lam : ComplexCharacterParameter F P)
    (hI : Continuous (fun z : LeftCosetSpace Γ × E => I φ lam z.2 z.1))
    {h : E → ℂ} (hh : Continuous h) (hhc : HasCompactSupport h) (e : E)
    (B : LeftCosetSpace Γ → ℝ) (hB : Integrable B μ)
    (hbound : ∀ x, ∀ y ∈ tsupport h, ‖I φ lam (e * y) x‖ ≤ B x) :
    let conv := fun x : LeftCosetSpace Γ => coverRightConvolution hπ h (parameterTwist hK π φ lam)
      ((σ (rationalInnerPoint F G w))⁻¹ * jV (Quotient.out x) * e)
    Integrable conv μ ∧ ∫ x, conv x ∂μ = coverRightConvolution hπ h (J φ lam) e := by
  intro conv
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace E := hπ.locallyCompactSpace
  let : SecondCountableTopology E := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  have hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (Vₐ : Set (AdelicGroupPoints F G)) := hClosed
  let : LocallyCompactSpace Vₐ := hClosed.locallyCompactSpace
  let : PolishSpace Vₐ := hClosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w))
  let : SFinite μ := by
    unfold intertwiningMeasure AdelicSubgroupPoints.normalizedHaarMeasure
      LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  let ν := coverHaarMeasure hπ
  let f (y : E) (x : LeftCosetSpace Γ) := h y * I φ lam (e * y) x
  have hc : Continuous (Function.uncurry f) :=
    (hh.comp continuous_fst).mul (hI.comp (continuous_snd.prodMk (continuous_const.mul continuous_fst)))
  have hf : Integrable (Function.uncurry f) (ν.prod μ) := by
    refine ((hh.integrable_of_hasCompactSupport hhc).norm.mul_prod hB).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    change ‖h z.1 * I φ lam (e * z.1) z.2‖ ≤ ‖h z.1‖ * B z.2
    by_cases hz : h z.1 = 0
    · simp [hz]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z.2 z.1 (subset_tsupport _ hz)) (norm_nonneg _)
  have hconv : conv = fun x => ∫ y, f y x ∂ν := by
    funext x
    unfold conv coverRightConvolution
    simp only [f, ν, intertwiningIntegrand, mul_assoc]
  rw [hconv]
  refine ⟨hf.integral_prod_right, (integral_integral_swap hf).symm.trans ?_⟩
  unfold coverRightConvolution
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact integral_const_mul _ _

end Convolution

/-- At sufficiently regular parameters, covering intertwining integrals are absolutely
convergent and continuous, and the untwisted operators admit smooth archimedean slices. -/
def CoverIntertwiningSmoothSlicesStatement : Prop :=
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
    IsIso (subgroupMultiplication l' iV) → IsWeylConjugation p l q l' w c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E)
      (jV : parabolicUnipotentImage F q iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU →
      IsUnipotentLift π σ _ jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N)),
      0 < N → IsClosedSubgroup rho →
    ∀ (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : E → ℂ),
    IsMaximalCompactSubgroup F G K →
    IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      let lift := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
      let T := intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam
      (∀ e, Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) lift w φ lam e)
        (intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w))) ∧ Continuous T ∧
      ∀ e, ∃ g : InfinitePlotSmoothFunctions F G, IsArchimedeanSlice π T e g.val

set_option maxHeartbeats 2500000 in
theorem coverIntertwiningSmoothSlices : CoverIntertwiningSmoothSlicesStatement.{u,v} := by
  classical
  intro F _ _ G P M U Q M' V A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT
    q _ iV l' _ π' w c hG hU hQ hV hmul hW E _ _ _ π σ jU jV hπ hσ hjU hjV
    K hK hK' N d rho hN hrho hsmooth hcalc φ hmax hφ
  let j := iV ≫ q
  let Γ := intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
  let measure := intertwiningMeasure F p iU j (innerAdelicPoint F G w)
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  let lift := jV.comp incl
  have hlift : IsUnipotentLift π σ _ lift :=
    ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift (incl x),
      fun x hx => hjV.rational (incl x) hx⟩
  have hφU (n : parabolicUnipotentImage F p iU) (e : E) : φ (jU n * e) = φ e :=
    hφ.1 _ (Subgroup.mem_sup_left ⟨n, rfl⟩) e
  obtain ⟨ψ, hψP, hψGrowth, hψ⟩ := exists_moderateGrowth_normMajorant hπ.surjective hφ.2.2.2.2 hφ.1
  rw [map_parabolicCoverSubgroup iU l hσ hjU] at hψP
  obtain ⟨R, hR⟩ := coverIntertwiningIntegralMajorant (iU := iU) (l' := l') (c := c)
    r hA hT w hK hσ hlift rho hN hrho hG hU hQ hV hmul hW ψ hψP hψGrowth
  refine ⟨R, fun lam hreg => ?_⟩
  obtain ⟨D, B, hD, hB, hB₀, hbd⟩ := hR lam hreg
  let weight (e : E) := adelicHeight F G rho (π e) ^ D
  have hWeight : Continuous weight :=
    ((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous).rpow_const
      (fun _ => Or.inr hD)
  let raw := intertwiningIntegral hK π σ iU j lift w φ lam
  obtain ⟨hint, hcont⟩ := coverIntertwiningIntegral_continuous_of_bound (iU := iU)
    (iV := iV) (q := q) w hK hπ hσ hjU hlift hU hφ.2.1.1 hφU lam B weight hB hB₀ hWeight
    (hbd φ hψ)
  have hEq : parameterTwist hK' π raw (-weylParameter l c π' lam) =
      intertwiningOperator hK hK' π σ iU l iV jV c π' w φ lam := by
    funext y
    exact mul_comm _ _
  refine ⟨hint, ?_, ?_⟩
  · rw [← hEq]
    exact hcont.mul ((hK'.continuous_heightPower _).comp hπ.isCoveringMap.continuous)
  intro x
  suffices h : ∃ g : InfinitePlotSmoothFunctions F G, IsArchimedeanSlice π raw x g.val by
    obtain ⟨g, hg⟩ := h
    rw [← hEq]
    exact exists_archimedeanSlice_parameterTwist hK' hπ hsmooth
      (adelicSmoothIwasawaHeight F G Q q K hK' hsmooth hmax) (-weylParameter l c π' lam) hg
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  let s := e.symm lam
  have hind := coverInducedConvolution F G P M U p iU l hG r.isCompatible.parabolic hU
    r.isCompatible.levi (r.isCompatible.levi.isIso_subgroupMultiplication_of_radical hU)
    E π σ jU hπ hσ hjU K hmax hK rho hN hrho hsmooth hcalc φ hφ e.toLinearMap s
  obtain ⟨m, k, b, cc, hk, -, -, hcc, heq⟩ := hind
  let twist := parameterTwist hK π φ lam
  have he (y : E) : ∑ i, b i s * coverRightConvolution hπ (k i) twist y = cc s * twist y := by
    simpa only [s, twist, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using heq s y
  have hI := continuous_coverIntertwiningIntegrand (iU := iU) (iV := iV) (q := q)
    w hK hπ hσ hjU hlift hU hφ.2.1.1 hφU lam
  let conv (y : E) (i : Fin m) (t : LeftCosetSpace Γ) := coverRightConvolution hπ (k i) twist
    ((σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * y)
  have hcov (y : E) (i : Fin m) :
      Integrable (conv y i) measure ∧
        (∫ t, conv y i t ∂measure) = coverRightConvolution hπ (k i) raw y := by
    obtain ⟨C, hC⟩ := ((hk i).1.2.1.isCompact.image
      (hWeight.comp (continuous_const.mul continuous_id) :
        Continuous fun z => weight (y * z))).bddAbove
    refine coverIntertwiningIntegral_convolution (jV := lift) iU j w hK hπ lam hI
      (hk i).1.1.1 (hk i).1.2.1 y (fun t => B t * C) (hB.mul_const C) ?_
    intro t z hz
    exact (hbd φ hψ t (y * z)).trans
      (mul_le_mul_of_nonneg_left (hC ⟨z, hz, rfl⟩) (hB₀ t))
  have hraw (y : E) : ∑ i, b i s * coverRightConvolution hπ (k i) raw y = cc s * raw y := by
    change _ = cc s * ∫ t, twist ((σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * y) ∂measure
    simp_rw [← (hcov y _).2, ← integral_const_mul]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact Eventually.of_forall fun t => he ((σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * y)
    · exact fun i _ => ((hcov y i).1).const_mul _
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : LocallyCompactSpace E := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  have hSlice (i : Fin m) (y : E) : ∃ g : InfinitePlotSmoothFunctions F G,
      IsArchimedeanSlice π (coverRightConvolution hπ (k i) raw) y g.val :=
    (coverRightConvolutionDifferentiation d hsmooth hcalc hπ (hk i).1 hcont.locallyIntegrable).2.1.2.1 y
  have hsum (S : Finset (Fin m)) : ∃ g : InfinitePlotSmoothFunctions F G,
      IsArchimedeanSlice π (∑ i ∈ S, b i s • coverRightConvolution hπ (k i) raw) x g.val := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp only [Finset.sum_empty]; exact Eventually.of_forall fun _ _ _ => rfl⟩
    | insert i S hi ih =>
      obtain ⟨h, hh⟩ := hSlice i x
      obtain ⟨g, hg⟩ := ih
      rw [Finset.sum_insert hi]
      exact ⟨b i s • h + g, (hh.smul (b i s)).add hg⟩
  obtain ⟨g, hg⟩ := hsum Finset.univ
  have heRaw : (cc s)⁻¹ • (∑ i, b i s • coverRightConvolution hπ (k i) raw) = raw := by
    funext y
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hraw, ← mul_assoc, inv_mul_cancel₀ hcc, one_mul]
  exact ⟨(cc s)⁻¹ • g, heRaw ▸ hg.smul (cc s)⁻¹⟩

end Langlands.Covering.CentralCover
