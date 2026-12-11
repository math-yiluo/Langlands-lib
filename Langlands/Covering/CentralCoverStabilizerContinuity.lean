import Langlands.Covering.CentralCoverConstantTermBruhat
import Langlands.Global.AdelicEisensteinStabilizerContinuity
import Langlands.Global.AdelicEisensteinUnfoldingGlobalMajorant

/-!
# Continuity of covering stabilizer integrals
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P V : GroupScheme (Spec (CommRingCat.of F))}
  (p : P ⟶ G) (j : V ⟶ G)
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}

local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
local notation "wA" => innerAdelicPoint F G w
local notation "wR" => rationalInnerPoint F G w
local notation "Γ" => stabilizerRationalSubgroup F p j wA

/-- Invariance under the lifted rational inducing parabolic makes the covering
stabilizer integrand independent of the chosen representative. -/
theorem coverStabilizerIntegrand_mk
    (hjV : IsUnipotentLift π σ _ jV) (Φ : E → ℂ)
    (hΦP : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e)
    (e : E) (x : Vₐ) :
    coverStabilizerIntegrand p j σ jV w Φ e (LeftCosetSpace.mk Γ x) =
      Φ ((σ wR)⁻¹ * jV x * e) := by
  let o := (LeftCosetSpace.mk Γ x).out
  let a := o * x⁻¹
  have ha : a ∈ Γ :=
    (LeftCosetSpace.mk_eq_mk_iff Γ x o).mp (LeftCosetSpace.mk_out Γ _).symm
  have haR := (mem_stabilizerRationalSubgroup_iff F p j wA a).mp ha
  have haAmb : a.val ∈ rationalSubgroup F G := by
    obtain ⟨r, hr⟩ := haR.1
    exact ⟨r.val, congrArg Subtype.val hr⟩
  let aR : rationalSubgroup F G := ⟨a.val, haAmb⟩
  let b := wR⁻¹ * aR * wR
  have hb : b.val ∈ rationalImage F p := haR.2
  have hL : jV a = σ aR := hjV.rational a haAmb
  have ho : o = a * x := by dsimp only [a]; group
  have hArg : (σ wR)⁻¹ * jV o * e = σ b * ((σ wR)⁻¹ * jV x * e) := by
    rw [ho, map_mul, hL]
    simp only [b, map_mul, map_inv]
    group
  change Φ ((σ wR)⁻¹ * jV o * e) = _
  rw [hArg, hΦP b hb]

variable [IsTopologicalGroup E] [IsAffine G.X.left]

/-- Joint continuity on the covering stabilizer quotient follows by descent
from the product of the adelic radical and the covering group. -/
theorem continuous_coverStabilizerIntegrand
    (hjV : IsUnipotentLift π σ _ jV) (Φ : E → ℂ) (hΦ : Continuous Φ)
    (hΦP : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e) :
    Continuous fun z : LeftCosetSpace Γ × E => coverStabilizerIntegrand p j σ jV w Φ z.2 z.1 := by
  have hq := (LeftCosetSpace.isOpenQuotientMap_mk Γ).prodMap
    (show IsOpenQuotientMap (id : E → E) from IsOpenQuotientMap.id)
  apply hq.continuous_comp_iff.mp
  change Continuous fun z : Vₐ × E => coverStabilizerIntegrand p j σ jV w Φ z.2
    (LeftCosetSpace.mk Γ z.1)
  simp_rw [coverStabilizerIntegrand_mk p j w hjV Φ hΦP]
  exact hΦ.comp ((continuous_const.mul (hjV.continuous.comp continuous_fst)).mul continuous_snd)

variable [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]

local notation "ν" => stabilizerMeasure F p j wA

/-- An integrable majorant on the stabilizer quotient with a continuous
external weight gives absolute integrability and a continuous integral. -/
def CoverStabilizerContinuityStatement
    (hπ : IsFiniteCentralCovering π) (hjV : IsUnipotentLift π σ _ jV) : Prop :=
  have := ‹IsTopologicalGroup E›;
  have := hπ
  have := hjV
  ∀ (Φ : E → ℂ), Continuous Φ →
    (∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e) →
    ∀ (B : LeftCosetSpace Γ → ℝ) (W : E → ℝ), Integrable B ν → (∀ x, 0 ≤ B x) → Continuous W →
      (∀ x e, ‖coverStabilizerIntegrand p j σ jV w Φ e x‖ ≤ B x * W e) →
      (∀ e, Integrable (coverStabilizerIntegrand p j σ jV w Φ e) ν) ∧
        Continuous (fun e => ∫ x, coverStabilizerIntegrand p j σ jV w Φ e x ∂ν)

set_option maxHeartbeats 1000000 in
theorem coverStabilizerContinuity
    (hπ : IsFiniteCentralCovering π) (hjV : IsUnipotentLift π σ _ jV) :
    CoverStabilizerContinuityStatement p j w hπ hjV := by
  intro Φ hΦ hΦP B W hB hB₀ hW hbound
  let hc := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace Vₐ := hc.locallyCompactSpace
  let : PolishSpace Vₐ := hc.polishSpace
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ
    (isDiscrete_stabilizerRationalSubgroup F p j wA)
  let f := coverStabilizerIntegrand p j σ jV w Φ
  have hf := continuous_coverStabilizerIntegrand p j w hjV Φ hΦ hΦP
  have hξ (e : E) : Continuous (f e) := hf.comp (continuous_id.prodMk continuous_const)
  have hη (x : LeftCosetSpace Γ) : Continuous (fun e => f e x) :=
    hf.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun e => (hB.mul_const (W e)).mono' (hξ e).aestronglyMeasurable
      (Eventually.of_forall fun x => hbound x e), continuous_iff_continuousAt.2 fun e => ?_⟩
  obtain ⟨chart, he, _⟩ := hπ.isCoveringMap.isLocalHomeomorph e
  let : FirstCountableTopology chart.source :=
    chart.toHomeomorphSourceTarget.isEmbedding.firstCountableTopology
  let : (𝓝 e).IsCountablyGenerated := by
    rw [← chart.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨e, he⟩]
    infer_instance
  have hnear : {z | W z < W e + 1} ∈ 𝓝 e :=
    (isOpen_lt hW continuous_const).mem_nhds (show W e < W e + 1 from lt_add_one _)
  change ContinuousAt (fun z => ∫ x, f z x ∂ν) e
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B x * (W e + 1))
    (Eventually.of_forall fun z => (hξ z).aestronglyMeasurable) ?_ (hB.mul_const _) ?_
  · filter_upwards [hnear] with z hz
    exact Eventually.of_forall fun x => (hbound x z).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hz) (hB₀ x))
  · exact Eventually.of_forall fun x => (hη x).continuousAt

variable {M U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
  [IsClosedImmersion p.hom.hom.left]
  {iU : U ⟶ P} {l : M ⟶ P} {K : Subgroup (AdelicGroupPoints F G)}

omit [IsTopologicalGroup E] in
/-- A linear fibre majorant with a summable Eisenstein bound also gives a
stabilizer majorant on the cover, with the same power of the external height. -/
theorem coverEisensteinStabilizerMajorant
    (hσ : IsRationalLift π σ) (hjV : IsUnipotentLift π σ _ jV)
    (hV : Smooth V.X.hom) (hVc : ConnectedSpace V.X.left) (hVu : IsUnipotent V)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hK : IsIwasawaCompact p K) {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (φ : E → ℂ) (ψ : AdelicGroupPoints F G → ℂ)
    (hψ : ∀ e, ‖φ e‖ ≤ ‖ψ (π e)‖)
    (hψP : Langlands.Automorphic.GroupSchemeFunctions.IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F p iU l) ψ)
    (lam : ComplexCharacterParameter F P)
    (b : ParabolicRationalCosets F p → ℝ) (d : ℝ)
    (hb : Summable b) (hb₀ : ∀ x, 0 ≤ b x) (hd : 0 ≤ d)
    (hbound : ∀ g x, ‖hK.eisensteinTerm ψ lam g x‖ ≤ b x * adelicHeight F G rho g ^ d) :
    ∃ B : LeftCosetSpace Γ → ℝ, Integrable B ν ∧ (∀ x, 0 ≤ B x) ∧
      ∀ x e, ‖coverStabilizerIntegrand p j σ jV w (parameterTwist hK π φ lam) e x‖ ≤
        B x * adelicHeight F G rho (π e) ^ d := by
  obtain ⟨B, hB, hB₀, hBbd⟩ :=
    eisensteinUnfoldingGlobalMajorant hK j w rho (iU := iU) (l := l)
      hN hV hVc hVu hl hU ψ hψP lam b d hb hb₀ hd hbound
  refine ⟨B, hB, hB₀, fun x e => ?_⟩
  let a := (σ wR)⁻¹ * jV (Quotient.out x) * e
  have ha : π a = wA⁻¹ * (Quotient.out x : Vₐ).val * π e := by
    rw [show π a = (π (σ wR))⁻¹ * π (jV (Quotient.out x)) * π e by simp only [a, map_mul, map_inv],
      hσ wR, hjV.lift]
    rfl
  have hnorm := mul_le_mul_of_nonneg_right (hψ a) (norm_nonneg (hK.heightPower lam (π a)))
  have hψTwist : ‖coverStabilizerIntegrand p j σ jV w (parameterTwist hK π φ lam) e x‖ ≤
      ‖hK.parameterTwist ψ lam (wA⁻¹ * (Quotient.out x : Vₐ).val * π e)‖ := by
    change ‖parameterTwist hK π φ lam a‖ ≤ _
    rw [← ha]
    simpa only [parameterTwist, IsIwasawaCompact.parameterTwist, norm_mul] using hnorm
  exact hψTwist.trans (hBbd x (π e))

end Langlands.Covering.CentralCover
