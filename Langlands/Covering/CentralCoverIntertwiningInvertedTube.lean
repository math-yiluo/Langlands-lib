import Langlands.Covering.CentralCoverIntertwiningInvertedRootExpansion
import Langlands.Covering.CentralCoverIntertwiningSmoothSlices
import Langlands.Global.AdelicIntertwiningInvertedRootHeight
import Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly
import Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  [∀ J, IsClosedImmersion (fam.p J).hom.hom.left]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (j : ∀ J, parabolicUnipotentImage F (fam.p J) (fam.iU J) →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {I J : StandardIndex F G fam.i fam.ν} (n : normalizerPoints fam.i)
  {c : fam.M J ⟶ fam.M I} {proj : fam.P J ⟶ fam.M J}

local notation "X" => ComplexCharacterParameter F (fam.P I)
local notation "r" => fam.rootPresentation I
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "Roots" => fam.invertedRoots I n
local notation "Reg" => (r).IsRegularParameter hA hT
local notation "InvReg" => fam.IsInvertedRootRegular I n
local notation "Aut" L => IsCoverAutomorphicFunctionOn hsmooth hcalc π
  (parabolicCoverSubgroup σ (fam.iU L) (fam.l L) (j L)) (K.comap (ofInfinite F G).toMonoidHom) rho
local notation "Op" => intertwiningOperator (hK I) (hK J) π σ (fam.iU I) (fam.l I)
  (fam.iU J) (j J) c proj n.val
local notation "qU" => fam.iU J ≫ fam.p J
local notation "W" => innerAdelicPoint F G n.val
local notation "Va" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range qU)
local notation "Γ" => intertwiningRationalSubgroup F (fam.p I) (fam.iU I) qU W
local notation "measure" => intertwiningMeasure F (fam.p I) (fam.iU I) qU W
local notation "integrand" => intertwiningIntegrand (hK I) π σ (fam.iU I) qU
  (coverRepresentedRadicalLift (fam.iU J) (j J)) n.val

omit [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left] in
private theorem continuous_integrand_fixed
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hj : ∀ L, IsUnipotentLift π σ _ (j L))
    (φ : E → ℂ) (hφ : (Aut I) φ) (lam : X) (g : E) :
    Continuous (integrand φ lam g) :=
  (continuous_coverIntertwiningIntegrand (iU := fam.iU I) (iV := fam.iU J) (q := fam.p J)
    n.val (hK I) hπ hσ (hj I)
    (isUnipotentLift_coverRepresentedRadicalLift (fam.iU J) (j J) (hj J))
    (fam.isUnipotentRadical I) hφ.2.1.1 (fun u x => hφ.1 _ (Subgroup.mem_sup_left ⟨u, rfl⟩) x)
    lam).comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 6000000 in
/-- Absolute convergence on the tube where the inverted roots are regular.
The majorant compares height powers with one parameter in the original
regular region. The inverted-root height formula gives the comparison. -/
theorem coverIntertwiningInvertedRootIntegrable
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hj : ∀ L, IsUnipotentLift π σ _ (j L)) (hKmax : IsMaximalCompactSubgroup F G K)
    (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c)
    (proj : fam.P J ⟶ fam.M J) (φ : E → ℂ) (hφ : (Aut I) φ) :
    ∃ R : ℝ, ∀ lam, InvReg R lam → ∀ g, Integrable (integrand φ lam g) measure := by
  classical
  have hG := fam.connectedReductive
  have hMul := Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication (fam.rootPresentation J)
    hG (fam.isUnipotentRadical J)
  obtain ⟨R₀, hR₀⟩ := coverIntertwiningSmoothSlices F G _ _ _ _ _ _ _ (fam.p I) (fam.iU I) (fam.l I)
    (fam.a I) r hA hT (fam.p J) (fam.iU J) (fam.l J) proj n.val c hG (fam.isUnipotentRadical I)
    (fam.isCompatible J).parabolic (fam.isUnipotentRadical J) hMul hw
    E π σ (j I) (j J) hπ hσ (hj I) (hj J) K (hK I) (hK J) rho hN hrho hsmooth hcalc φ hKmax hφ
  obtain ⟨lam₀, hReg₀⟩ := (r).exists_regularParameter hA hT R₀
  have hInt₀ := (hR₀ lam₀ hReg₀).1
  obtain ⟨k, β, C, hβ, hform⟩ := fam.exists_norm_heightPower_inv_eq_exp_sum hK n hw
  let L (s : Fin k) (lam : X) :=
    (r).realRootFunctional hA hT (β s) (parameterRealPart F (fam.P I) lam)
  let R := ∑ s, |L s lam₀|
  refine ⟨R, fun lam hlam g => ?_⟩
  have hdiff (s : Fin k) : 0 ≤ L s (lam - lam₀) := by
    have hle : L s lam₀ ≤ L s lam := ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun s => |L s lam₀|) (fun s _ => abs_nonneg _) (Finset.mem_univ s))).trans (hlam (β s) (hβ s)).le
    simpa only [L, map_sub] using sub_nonneg.mpr hle
  obtain ⟨rank, ⟨e⟩⟩ := exists_complexParameterEquiv hG (fam.isCompatible I).parabolic
  obtain ⟨B, hB, hRight⟩ := (hK I).exists_norm_heightPower_mul_le (C := {π g})
    isCompact_singleton e.toLinearMap (isCompact_singleton (x := e.symm (lam - lam₀)))
  let C₀ := B * Real.exp (∑ s, C s * L s (lam - lam₀))
  have hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G qU
  let : LocallyCompactSpace Va := hClosed.locallyCompactSpace
  let : PolishSpace Va := hClosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F (fam.p I) (fam.iU I) qU W)
  refine ((hInt₀ g).norm.const_mul C₀).mono'
    (continuous_integrand_fixed fam hK π σ j rho hsmooth hcalc n hπ hσ hj φ hφ lam g).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  let v : Va := Quotient.out x
  let y := (σ (rationalInnerPoint F G n.val))⁻¹ * coverRepresentedRadicalLift (fam.iU J) (j J) v * g
  let y₀ := W⁻¹ * v.val
  have hy : π y = y₀ * π g := by
    have hv := (isUnipotentLift_coverRepresentedRadicalLift (fam.iU J) (j J) (hj J)).lift v
    simp only [y, map_mul, map_inv, hσ (rationalInnerPoint F G n.val), hv]
    rfl
  obtain ⟨u, hu⟩ := v.property
  have hu' : map F (fam.U J) G qU u = v.val := hu
  obtain ⟨κ, hκ, hκform⟩ := hform u
  have hHeight : ‖(hK I).heightPower (lam - lam₀) y₀‖ ≤ Real.exp (∑ s, C s * L s (lam - lam₀)) := by
    change ‖(hK I).heightPower (lam - lam₀) (W⁻¹ * v.val)‖ ≤ _
    rw [← hu', hκform]
    exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hκ s) (hdiff s))
  have hHeight' : ‖(hK I).heightPower (lam - lam₀) (π y)‖ ≤ C₀ := by
    rw [hy]
    have h := hRight y₀ (π g) (mem_singleton _) (e.symm (lam - lam₀)) (mem_singleton _)
    simp only [LinearEquiv.coe_coe, e.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left hHeight hB.le)
  change ‖φ y * (hK I).heightPower lam (π y)‖ ≤ C₀ * ‖φ y * (hK I).heightPower lam₀ (π y)‖
  rw [← sub_add_cancel lam lam₀, (hK I).heightPower_add', norm_mul, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hHeight' (norm_nonneg ((hK I).heightPower lam₀ (π y))))
    (norm_nonneg (φ y))).trans_eq (by ring)

omit [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left] in
private theorem differentiableOn_coverIntertwining_of_integrable
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hj : ∀ L, IsUnipotentLift π σ _ (j L)) (φ : E → ℂ) (hφ : (Aut I) φ)
    {m : ℕ} (e : (Fin m → ℂ) ≃ₗ[ℂ] X) (g : E)
    {S : Set (Fin m → ℂ)} (hS : IsOpen S)
    (hint : ∀ s ∈ S, Integrable (integrand φ (e s) g) measure) :
    DifferentiableOn ℂ (fun s => Op φ (e s) g) S := by
  have hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G qU
  let : LocallyCompactSpace Va := hClosed.locallyCompactSpace
  let : PolishSpace Va := hClosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F (fam.p I) (fam.iU I) qU W)
  let f (s : Fin m → ℂ) := integrand φ (e s) g
  let y (x : LeftCosetSpace Γ) :=
    (σ (rationalInnerPoint F G n.val))⁻¹ * coverRepresentedRadicalLift (fam.iU J) (j J) (Quotient.out x) * g
  have hnorm (x : LeftCosetSpace Γ) : ConvexOn ℝ univ (fun s => ‖f s x‖) :=
    convexOn_norm_mul_cexp_linear (φ (y x))
      (((complexParameterPairing F (fam.P I)).flip ((hK I).height (π (y x)))).comp e.toLinearMap)
  have hmeas (s) : AEStronglyMeasurable (f s) measure :=
    (continuous_integrand_fixed fam hK π σ j rho hsmooth hcalc n hπ hσ hj φ hφ (e s) g).aestronglyMeasurable
  have hdiff (x : LeftCosetSpace Γ) : Differentiable ℂ (fun s => f s x) :=
    (differentiable_const _).mul (differentiable_heightPower_comp_linearMap (hK I) e.toLinearMap (π (y x)))
  have hI := differentiableOn_integral_interior_of_convex_norm hdiff hmeas hnorm
  have hSW : S ⊆ interior {s | Integrable (f s) measure} := hS.subset_interior_iff.mpr hint
  exact (differentiable_heightPower_comp_linearMap (hK J) (-(weylParameter (fam.l I) c proj).comp e.toLinearMap) (π g)
    ).differentiableOn.mul (hI.mono hSW)

/-- In the inverted-root regular tube the covering integral agrees with a
meromorphic finite expansion whose domain contains that entire tube. -/
def CoverIntertwiningInvertedTubeStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π → IsRationalLift π σ → (∀ L, IsUnipotentLift π σ _ (j L)) →
  IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
  IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c → fam.l J ≫ proj = 𝟙 _ →
  ∀ φ : E → ℂ, (Aut I) φ →
    ∃ (k : ℕ) (ψ : Fin k → E → ℂ) (coeff : Fin k → X → ℂ) (D : Set X) (R : ℝ),
      (∀ i, (Aut J) (ψ i)) ∧ (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) ∧
      (∀ i, HasRootHyperplanePoles ((r).rootFunctional hA hT) Roots (coeff i) D) ∧
      ∀ lam, InvReg R lam → lam ∈ D ∧ ∀ g, Op φ lam g = ∑ i, coeff i lam * ψ i g

set_option maxHeartbeats 8500000 in
theorem coverIntertwiningInvertedTube :
    CoverIntertwiningInvertedTubeStatement.{u, v} fam hK π σ j rho hsmooth hcalc n (c := c) (proj := proj) := by
  intro hπ hσ hj hKmax hN hrho hw hproj φ hφ
  classical
  obtain ⟨k₀, ψ₀, coeff₀, D, hD, hψ₀, hmer₀, ⟨R₀, hR₀⟩, hfac₀⟩ :=
    coverIntertwiningInvertedRootExpansion fam hK π σ j rho hsmooth hcalc hπ hσ hj hKmax hN hrho
      I J n c proj hw hproj φ hφ
  obtain ⟨R, hR⟩ := coverIntertwiningInvertedRootIntegrable fam hK π σ j rho hsmooth hcalc n
    hπ hσ hj hKmax hN hrho hw proj φ hφ
  let T := {lam : X | InvReg R lam}
  have hfin : (Roots).Finite :=
    ((((hT).finite_positiveRelativeRoots fam.i fam.ν).image (fun α => fam.f I ≫ α)).subset
      (fun _ hβ => by obtain ⟨-, α, hα, rfl⟩ := hβ.1; exact ⟨α, hα, rfl⟩))
  let L (β : characterLattice (fam.A I)) (m : ℕ) (e : (Fin m → ℂ) ≃ₗ[ℂ] X) :=
    Complex.reCLM.comp ((((r).rootFunctional hA hT β).comp e.toLinearMap).toContinuousLinearMap.restrictScalars ℝ)
  have hPre (m) (e : (Fin m → ℂ) ≃ₗ[ℂ] X) :
      e ⁻¹' T = ⋂ β ∈ hfin.toFinset, {s | R < L β m e s} := by
    ext s
    simp only [mem_preimage, T, mem_ofPred_eq, StandardParabolicFamily.IsInvertedRootRegular,
      mem_iInter, hfin.mem_toFinset]
    have hL (β : characterLattice (fam.A I)) : L β m e s =
        (r).realRootFunctional hA hT β (parameterRealPart F (fam.P I) (e s)) := by
      change (((r).rootFunctional hA hT β) (e s)).re = _
      exact fam.re_rootFunctional I β (e s)
    simp only [hL]
  have hTo (m) (e : (Fin m → ℂ) ≃ₗ[ℂ] X) : IsOpen (e ⁻¹' T) := by
    rw [hPre]
    exact isOpen_biInter_finset fun β _ => isOpen_lt continuous_const (L β m e).continuous
  have hTc (m) (e : (Fin m → ℂ) ≃ₗ[ℂ] X) : Convex ℝ (e ⁻¹' T) := by
    rw [hPre]
    exact convex_iInter fun β => convex_iInter fun _ => convex_halfSpace_gt (L β m e).toLinearMap.isLinear R
  obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive (fam.isCompatible I).parabolic
  let : FiniteDimensional ℂ X := LinearEquiv.finiteDimensional e
  obtain ⟨k, sub, hli, hSpan⟩ := exists_fin_linearIndependent_subfamily ψ₀
  choose A hAexp using hSpan
  let ψ := ψ₀ ∘ sub
  let coeff (t : Fin k) (mu : X) := ∑ j, coeff₀ j mu * A j t
  have hExpand (mu : X) (hmu : Reg R₀ mu) (g : E) : Op φ mu g = ∑ t, coeff t mu * ψ t g := by
    rw [show Op φ mu g = ∑ i, coeff₀ i mu * ψ₀ i g from hR₀ mu hmu g]
    exact sum_mul_eq_sum_of_expansion ψ₀ ψ A hAexp (fun j => coeff₀ j mu) g
  choose length point co hEval using fun t => exists_points_coeff_eq hli t
  let actual (t : Fin k) (mu : X) := ∑ j, Op φ mu (point t j) * co t j
  let new (t : Fin k) (mu : X) := if mu ∈ T then actual t mu else coeff t mu
  have hd (m') (e' : (Fin m' → ℂ) ≃ₗ[ℂ] X) (g : E) :
      DifferentiableOn ℂ (fun s => Op φ (e' s) g) (e' ⁻¹' T) :=
    differentiableOn_coverIntertwining_of_integrable fam hK π σ j rho hsmooth hcalc n (c := c) (proj := proj)
      hπ hσ hj φ hφ e' g (hTo m' e') fun s hs => hR (e' s) hs g
  have hActual (m') (e' : (Fin m' → ℂ) ≃ₗ[ℂ] X) (t : Fin k) :
      DifferentiableOn ℂ (fun s => actual t (e' s)) (e' ⁻¹' T) :=
    DifferentiableOn.fun_sum fun j _ => (hd m' e' (point t j)).mul_const (co t j)
  let O := {s | Reg (max R₀ R) (e s)}
  have hOo : IsOpen O := (r).isOpen_regularParameter_inCoordinates hA hT _ e
  have hOne : O.Nonempty := (r).nonempty_regularParameter_inCoordinates hA hT _ e
  have hReg₀ (s) (hs : s ∈ O) : Reg R₀ (e s) :=
    fun α hα => (le_max_left R₀ R).trans_lt (hs α hα)
  have hOT : O ⊆ e ⁻¹' T := fun s hs β hβ => (le_max_right R₀ R).trans_lt (hs β hβ.1)
  have hOn (t : Fin k) (s) (hs : s ∈ O) : coeff t (e s) = actual t (e s) := by
    rw [hEval t (fun j => coeff j (e s))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hExpand (e s) (hReg₀ s hs) (point t j)]
  have hOnTube (mu : X) (hmu : mu ∈ T) (g : E) : Op φ mu g = ∑ t, actual t mu * ψ t g := by
    obtain ⟨s₀, hs₀⟩ := hOne
    have h := eqOn_of_isPreconnected_of_eventuallyEq (hd m e g)
      (DifferentiableOn.fun_sum fun t _ => (hActual m e t).mul_const (ψ t g))
      (hTo m e) (hTc m e).isPreconnected (hOT hs₀) (eventually_of_mem (hOo.mem_nhds hs₀) fun s hs => by
        change Op φ (e s) g = ∑ t, actual t (e s) * ψ t g
        rw [hExpand (e s) (hReg₀ s hs) g]
        exact Finset.sum_congr rfl fun t _ => by rw [hOn t s hs])
      (show e.symm mu ∈ e ⁻¹' T by simpa using hmu)
    simpa using h
  have hMer (t : Fin k) : IsMeromorphicInCoordinatesOn (coeff t) D :=
    isMeromorphicInCoordinatesOn_sum' Finset.univ hD fun j _ => (hmer₀ j).mul_const' hD (A j t)
  have hPoles (t : Fin k) : HasRootHyperplanePoles ((r).rootFunctional hA hT) Roots (coeff t) D :=
    HasRootHyperplanePoles.sum_mul Finset.univ (fun j _ => (hfac₀ j).hasRootHyperplanePoles) fun j => A j t
  have hAgree (t : Fin k) (mu : X) (hmu : mu ∈ T ∩ D) : actual t mu = coeff t mu := by
    have h := eqOn_of_meromorphic_of_isPreconnected_inCoordinates (hTo m e) (hTc m e).isPreconnected
      (hActual m e t) ((hMer t).2 m e) hOo hOne hOT (fun s hs => (hOn t s hs).symm)
    simpa using h (show e.symm mu ∈ e ⁻¹' T ∩ e ⁻¹' D by simpa using hmu)
  have hNewMer (t : Fin k) : IsMeromorphicInCoordinatesOn (new t) (D ∪ T) := by
    refine ⟨inferInstance, fun m' e' => ?_⟩
    have hEq : new t ∘ e' = (e' ⁻¹' T).piecewise (fun s => actual t (e' s)) (coeff t ∘ e') := by
      funext s
      simp only [Function.comp_apply, Set.piecewise, new, mem_preimage]
    rw [hEq, preimage_union]
    exact isMeromorphicOn_piecewise_of_eqOn ((hMer t).2 m' e') (hTo m' e') (hActual m' e' t)
      fun s hs => hAgree t (e' s) ⟨hs.1, hs.2⟩
  have hNewPoles (t : Fin k) : HasRootHyperplanePoles ((r).rootFunctional hA hT) Roots (new t) (D ∪ T) :=
    (hPoles t).of_eqOn_of_isMeromorphicInCoordinatesOn subset_union_left (fun m' e' => (hD m' e').2)
      (hNewMer t) fun x hx => by
        by_cases hxT : x ∈ T
        · exact (hAgree t x ⟨hxT, hx⟩).symm.trans (ite_eq_left hxT).symm
        · exact (ite_eq_right hxT).symm
  refine ⟨k, ψ, new, D ∪ T, R, fun i => hψ₀ (sub i), hNewMer, hNewPoles, fun lam hlam => ⟨Or.inr hlam, ?_⟩⟩
  intro g
  simpa only [new, ite_eq_left (show lam ∈ T from hlam)] using hOnTube lam hlam g

end Langlands.Covering.CentralCover
