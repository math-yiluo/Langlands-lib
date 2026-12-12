import Langlands.Covering.CentralCoverEisensteinAbsoluteConvergence
import Langlands.Covering.CentralCoverIntertwiningRadicalInvariance
import Langlands.Global.AdelicIntertwiningModerateGrowthProof
import Langlands.Global.AdelicIntertwiningIntegrability

/-! Absolute convergence of the covering intertwining integral from an invariant
majorant on the linear group. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open Langlands.Automorphic.GroupSchemeFunctions (HasModerateGrowthFunction innerAdelicPoint)

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} {iV : V ⟶ Q} {l' : M' ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left]
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) {c : M' ⟶ M}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ _ jU) (hjV : IsUnipotentLift π σ _ jV)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)

local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
local notation "Γ" => intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "μ" => intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "I" => intertwiningIntegrand hK π σ iU (iV ≫ q) jV w

include hπ hσ hjU hjV in
omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left] in
/-- The integrand on the radical quotient is jointly continuous for continuous
functions invariant under the lifted inducing radical. -/
theorem continuous_coverIntertwiningIntegrand
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) {φ : E → ℂ}
    (hc : Continuous φ) (hφ : ∀ n : parabolicUnipotentImage F p iU, ∀ e, φ (jU n * e) = φ e)
    (lam : ComplexCharacterParameter F P) :
    Continuous (fun z : LeftCosetSpace Γ × E => I φ lam z.2 z.1) := by
  have hquot := (LeftCosetSpace.isOpenQuotientMap_mk Γ).prodMap
    (show IsOpenQuotientMap (id : E → E) from IsOpenQuotientMap.id)
  apply hquot.continuous_comp_iff.mp
  change Continuous (fun z : Vₐ × E => I φ lam z.2 (LeftCosetSpace.mk Γ z.1))
  have hArg : Continuous (fun z : Vₐ × E => (σ (rationalInnerPoint F G w))⁻¹ * jV z.1 * z.2) :=
    (continuous_const.mul (hjV.continuous.comp continuous_fst)).mul continuous_snd
  have hEq : (fun z : Vₐ × E => I φ lam z.2 (LeftCosetSpace.mk Γ z.1)) =
      fun z => parameterTwist hK π φ lam ((σ (rationalInnerPoint F G w))⁻¹ * jV z.1 * z.2) :=
    funext fun z => coverIntertwiningIntegrand_mk hK iU (iV ≫ q) w hπ hσ hjU hjV hU hφ lam z.2 z.1
  rw [hEq]
  exact (hc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)).comp hArg

/-- An invariant moderate-growth majorant on the base group controls the
covering intertwining integrands for all inducing functions it dominates.
The threshold is independent of the particular dominated function. -/
def CoverIntertwiningIntegralMajorantStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := hσ
  have := hjV
  have := hN
  have := hrho
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
  IsIso (subgroupMultiplication l' iV) → IsWeylConjugation p l q l' w c →
  ∀ ψ : AdelicGroupPoints F G → ℂ,
    Langlands.Automorphic.GroupSchemeFunctions.IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F p iU l) ψ → HasModerateGrowthFunction F G rho ψ →
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∃ (d : ℝ) (B : LeftCosetSpace Γ → ℝ), 0 ≤ d ∧ Integrable B μ ∧ (∀ x, 0 ≤ B x) ∧
        ∀ φ : E → ℂ, (∀ e, ‖φ e‖ ≤ ‖ψ (π e)‖) →
          ∀ x e, ‖I φ lam e x‖ ≤ B x * adelicHeight F G rho (π e) ^ d

set_option maxHeartbeats 1700000 in
omit [IsTopologicalGroup E] in
theorem coverIntertwiningIntegralMajorant :
    CoverIntertwiningIntegralMajorantStatement (iU := iU) (l' := l') (c := c)
      r hA hT w hK hσ hjV rho hN hrho := by
  intro hG hU hQ hV hmul hW ψ hψ hψGrowth
  obtain ⟨R, hR⟩ := eisensteinGlobalMajorant F G P M U A p iU l a r hA hT hG hU hK rho hN hrho
    ψ hψ hψGrowth
  refine ⟨R, fun lam hlam => ?_⟩
  obtain ⟨b, d, hb, hb₀, hd, hbound⟩ := hR lam hlam
  have hClass : ∀ δ δ' : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (iV ≫ q)),
      intertwiningRationalCoset F p w δ = intertwiningRationalCoset F p w δ' →
      δ'.val * δ.val⁻¹ ∈ Γ := by
    intro δ δ' heq
    have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
    rw [parabolicRationalSubgroup, Subgroup.mem_subgroupOf] at hrel
    obtain ⟨z, -, hz⟩ := hrel
    exact mul_inv_mem_intertwiningRationalSubgroup r w hG hU hQ hV hmul hW δ.2 δ'.2 ⟨z, hz⟩
  obtain ⟨B, hB, hB₀, hBbound⟩ := exists_integrable_unfolding_majorant hK (iV ≫ q) w rho hN
    hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent Γ
    (isDiscrete_intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w))
    hClass r.isCompatible.levi hU ψ hψ lam b hb hb₀ d hd hbound
  refine ⟨d, B, hd, hB, hB₀, fun φ hφ x e => ?_⟩
  let y := (σ (rationalInnerPoint F G w))⁻¹ * jV (Quotient.out x) * e
  have hy : π y = (innerAdelicPoint F G w)⁻¹ * (Quotient.out x : Vₐ).val * π e := by
    simp only [y, map_mul, map_inv, hσ (rationalInnerPoint F G w), hjV.lift]
    rfl
  have hnorm := mul_le_mul_of_nonneg_right (hφ y) (norm_nonneg (hK.heightPower lam (π y)))
  have hz := hBbound x (π e)
  rw [← hy] at hz
  change ‖parameterTwist hK π φ lam y‖ ≤ _
  exact (show ‖parameterTwist hK π φ lam y‖ ≤ ‖hK.parameterTwist ψ lam (π y)‖ by
    simpa only [parameterTwist, IsIwasawaCompact.parameterTwist, norm_mul] using hnorm).trans hz

include hπ hσ hjU hjV in
omit [IsAffineHom G.X.hom] in
/-- The pointwise majorant with a continuous external weight gives absolute
integrability and continuity of the covering intertwining integral. -/
theorem coverIntertwiningIntegral_continuous_of_bound
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) {φ : E → ℂ}
    (hc : Continuous φ) (hφ : ∀ n : parabolicUnipotentImage F p iU, ∀ e, φ (jU n * e) = φ e)
    (lam : ComplexCharacterParameter F P) (B : LeftCosetSpace Γ → ℝ) (W : E → ℝ)
    (hB : Integrable B μ) (hB₀ : ∀ x, 0 ≤ B x) (hW : Continuous W)
    (hbound : ∀ x e, ‖I φ lam e x‖ ≤ B x * W e) :
    (∀ e, Integrable (I φ lam e) μ) ∧ Continuous (intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam) := by
  have hClosed := AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iV ≫ q)
  let : PolishSpace Vₐ := hClosed.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w))
  have hIntg := continuous_coverIntertwiningIntegrand (iU := iU) (iV := iV) (q := q)
    w hK hπ hσ hjU hjV hU hc hφ lam
  have hξ (e : E) : Continuous (I φ lam e) := hIntg.comp (continuous_id.prodMk continuous_const)
  have hη (x : LeftCosetSpace Γ) : Continuous (fun e => I φ lam e x) :=
    hIntg.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun e => (hB.mul_const (W e)).mono' (hξ e).aestronglyMeasurable
      (Eventually.of_forall fun x => hbound x e), continuous_iff_continuousAt.2 fun e => ?_⟩
  obtain ⟨chart, he, _⟩ := hπ.isCoveringMap.isLocalHomeomorph e
  let : FirstCountableTopology chart.source :=
    chart.toHomeomorphSourceTarget.isEmbedding.firstCountableTopology
  let : (𝓝 e).IsCountablyGenerated := by
    rw [← chart.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨e, he⟩]
    infer_instance
  have hnear : {y | W y < W e + 1} ∈ 𝓝 e :=
    (isOpen_lt hW continuous_const).mem_nhds (show W e < W e + 1 from lt_add_one _)
  change ContinuousAt (fun y => ∫ x, I φ lam y x ∂μ) e
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B x * (W e + 1))
    (Eventually.of_forall fun y => (hξ y).aestronglyMeasurable) ?_ (hB.mul_const _) ?_
  · filter_upwards [hnear] with y hy
    exact Eventually.of_forall fun x => (hbound x y).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hy) (hB₀ x))
  · exact Eventually.of_forall fun x => (hη x).continuousAt

end Langlands.Covering.CentralCover
