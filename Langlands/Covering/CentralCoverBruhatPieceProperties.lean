import Langlands.Covering.CentralCoverStabilizerInvariance
import Langlands.Covering.CentralCoverConstantTermContinuity
import Langlands.Covering.CentralCoverConstantTermOrbitHeightBound
import Langlands.Covering.CentralCoverIntertwiningRadicalInvariance
import Langlands.Global.IntertwiningDifference.Family

/-!
# Regular Bruhat piece integrals on a finite central covering
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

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
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (S : ConstantTermSummand p iU q iV l' r.data.i K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jU : parabolicUnipotentImage F p iU →* E} (hjU : IsUnipotentLift π σ _ jU)
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}
  (hjV : IsUnipotentLift π σ _ jV)
  {jUS : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (S.iU' ≫ S.f ≫ p)) →* E}
  {jVS : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (S.iV' ≫ S.g' ≫ q)) →* E}
  (hjUS : IsUnipotentLift π σ _ jUS) (hjVS : IsUnipotentLift π σ _ jVS)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (φ : E → ℂ)

local notation "p₁" => (S.f ≫ p)
local notation "q₁" => (S.g' ≫ q)
local notation "u₁" => (S.iU' ≫ S.f ≫ p)
local notation "v₁" => (S.iV' ≫ S.g' ≫ q)
local notation "wA" => innerAdelicPoint F G S.w
local notation "CT" => coverSubgroupConstantTerm u₁ jUS
local notation "μ₀" => intertwiningMeasure F p₁ S.iU' v₁ wA
local notation "μ₁" => stabilizerMeasure F p (iV ≫ q) wA

/-- In the regular convergence region the inner Bruhat integral agrees with
the stabilizer integral. It is continuous, has moderate growth, and is
invariant under the lifted rational target parabolic and adelic target radical. -/
def CoverBruhatPiecePropertiesStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := hπ
  have := hσ
  have := hjU
  have := hjV
  have := hjUS
  have := hjVS
  have := hN
  have := hrho
  have := ‹IsTopologicalGroup E›
  IsConnectedReductive G →
    LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    Continuous φ → IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      let inner := intertwiningIntegrand S.iwasawa π σ S.iU' v₁ jVS S.w (CT φ) (parameterRestrict S.f lam)
      let Pint := intertwiningIntegral S.iwasawa π σ S.iU' v₁ jVS S.w (CT φ) (parameterRestrict S.f lam)
      (∀ e : E, Integrable (inner e) μ₀ ∧
        Pint e = coverStabilizerIntegral p q iV S.w (σ := σ) (jV := jV)
          (parameterTwist hK π φ lam) e) ∧
      Continuous Pint ∧ HasModerateGrowth rho π Pint ∧
      (∀ b : rationalSubgroup F G, b.val ∈ rationalImage F q₁ → ∀ e, Pint (σ b * e) = Pint e) ∧
      (∀ b e, Pint (jVS b * e) = Pint e)

set_option maxHeartbeats 2600000 in
theorem coverBruhatPieceProperties : CoverBruhatPiecePropertiesStatement
    r hA hT hK S hπ hσ hjU hjV hjUS hjVS rho hN hrho φ := by
  intro hG hU hQ hV hφ hφinv hφgrowth
  let hl := r.isCompatible.levi
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨ψ, hψinv, hψgrowth, hψnorm⟩ :=
    exists_moderateGrowth_normMajorant hπ.surjective hφgrowth hφinv
  rw [map_parabolicCoverSubgroup iU l hσ hjU] at hψinv
  obtain ⟨R, hR⟩ := eisensteinGlobalMajorant F G P M U A p iU l a r hA hT hG hU
    hK rho hN hrho ψ hψinv hψgrowth
  refine ⟨R, fun lam hlam => ?_⟩
  intro inner Pint
  obtain ⟨b, d, hb, hb₀, hd, hBd⟩ := hR lam hlam
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ :=
    hφ.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦP (z : rationalSubgroup F G) (hz : z.val ∈ rationalImage F p) (e : E) :
      Φ (σ z * e) = Φ e := parameterTwist_rational_mul hK hσ hjU hφinv hl hU lam z hz e
  have hΦU (n : parabolicUnipotentImage F p iU) (e : E) : Φ (jU n * e) = Φ e :=
    parameterTwist_unipotent_mul hK hjU hφinv hU.1.isUnipotent lam n e
  let US := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u₁)
  have hUS (z : US) (hz : z.val ∈ rationalSubgroup F G) : z.val ∈ rationalImage F p := by
    have h : z ∈ AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range u₁) := by
      rw [rationalSubgroup_range_eq_latticeOf u₁ S.closedU]
      exact hz
    exact rationalImage_comp_le (S.iU' ≫ S.f) p (by
      simpa only [Category.assoc] using (mem_rationalSubgroup_range_iff _ _).mp h)
  have hΦR (z : US) (hz : z.val ∈ rationalSubgroup F G) (e : E) :
      Φ (σ ⟨z.val, hz⟩ * e) = Φ e := hΦP _ (hUS z hz) e
  obtain ⟨B, hB, hB₀, hBbd⟩ := coverEisensteinStabilizerMajorant p (iV ≫ q) S.w hσ hjV
    hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent hl hU hK rho hN φ ψ hψnorm hψinv
    lam b d hb hb₀ hd hBd
  have hW : Continuous (fun e => adelicHeight F G rho (π e) ^ d) :=
    ((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous).rpow_const fun _ => Or.inr hd
  obtain ⟨hInt, hCont⟩ := coverStabilizerContinuity p (iV ≫ q) S.w hπ hjV Φ hΦc hΦP
    B (fun e => adelicHeight F G rho (π e) ^ d) hB hB₀ hW hBbd
  have hfactor (e : E) : CT Φ e = CT φ e * hK.heightPower lam (π e) := by
    unfold coverSubgroupConstantTerm
    rw [← integral_mul_const]
    congr 1
    funext y
    let n : US := Quotient.out y
    change Φ (jUS n * e) = φ (jUS n * e) * hK.heightPower lam (π e)
    simp only [Φ, parameterTwist, map_mul, hjUS.lift n]
    obtain ⟨z, hz⟩ := n.property
    change map F S.U' G u₁ z = n.val at hz
    have hpower := hK.heightPower_unipotent_mul S.radicalU.1.isUnipotent (S.iU' ≫ S.f) lam z (π e)
    rw [Category.assoc] at hpower
    rw [← hz, hpower]
  have hident (e : E) : Integrable (inner e) μ₀ ∧
      Pint e = coverStabilizerIntegral p q iV S.w (σ := σ) (jV := jV) Φ e := by
    have htwist : inner e = fun x =>
        CT Φ ((σ (rationalInnerPoint F G S.w))⁻¹ * jVS (Quotient.out x) * e) := by
      funext x
      simp only [inner, intertwiningIntegrand, parameterTwist, hfactor, hK.heightPower_restrict]
    change Integrable (inner e) μ₀ ∧ (∫ x, inner e x ∂μ₀) = _
    rw [htwist]
    have hGeom := unfoldingSubgroupStructure_of_datum F p iU q iV S.w S.f S.iU' S.g' S.iV'
      hG r.isCompatible.parabolic hU hQ hV S.parabolicP S.radicalU S.parabolicQ S.radicalV S.datum
    exact coverGeometricUnfolding F G P U Q V S.P' S.U' S.Q' S.V' p iU q iV S.w
      S.f S.iU' S.g' S.iV' hU hV S.radicalU S.radicalV hGeom E π σ hπ hσ
      jU jV jUS jVS hjU hjV hjUS hjVS Φ hΦc hΦU hΦR e (hInt e).2
  have hEq : Pint = coverStabilizerIntegral p q iV S.w (σ := σ) (jV := jV) Φ := funext fun e => (hident e).2
  refine ⟨hident, hEq ▸ hCont, ?_, ?_, ?_⟩
  · let scale : ℝ := (N : ℝ) ^ (∑ v : InfinitePlace F, v.mult)
    have hscale : 0 < scale := pow_pos (Nat.cast_pos.mpr hN) _
    let M₀ := max (∫ x, B x ∂μ₁) 1
    have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨M₀ * scale ^ d, mul_pos hM₀ (Real.rpow_pos_of_pos hscale _), d, fun e => ?_⟩
    have hnonneg := (adelicSourceNorm_pos F G rho hN (π e)).le
    calc
      ‖Pint e‖ ≤ (∫ x, B x ∂μ₁) * adelicHeight F G rho (π e) ^ d := by
        rw [hEq, coverStabilizerIntegral, ← integral_mul_const]
        exact norm_integral_le_of_norm_le (hB.mul_const _) (Filter.Eventually.of_forall fun x => hBbd x e)
      _ ≤ M₀ * adelicHeight F G rho (π e) ^ d :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_le_one.trans (one_le_adelicHeight F G rho hN _)) _)
      _ = M₀ * scale ^ d * adelicSourceNorm F G rho (π e) ^ d := by
        rw [adelicHeight_eq_scalar_mul_sourceNorm]
        change M₀ * (scale * adelicSourceNorm F G rho (π e)) ^ d = _
        rw [Real.mul_rpow hscale.le hnonneg, mul_assoc]
  · intro z hz e
    rw [hEq]
    exact coverStabilizerInvariance p q iV S.w hV hjV Φ hΦP hπ hσ z (S.datum.rationalImage_right ▸ hz) e
  · have hComp := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F u₁
      S.radicalU.1.smooth S.radicalU.1.connectedSpace S.radicalU.1.isUnipotent
    have hφR (z : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range u₁)) (e : E) :
        φ (jUS z.val * e) = φ e := by
      obtain ⟨t, ht⟩ := z.property
      have hz : z.val.val ∈ rationalSubgroup F G := ⟨t.val, congrArg Subtype.val ht⟩
      rw [hjUS.rational z.val hz]
      exact hφinv _ (rationalLift_mem_parabolicCoverSubgroup hjU hl hU _ (hUS z.val hz)) e
    have hCT := (coverConstantTermContinuity F G S.U' u₁ hComp E jUS hjUS.continuous φ hφ hφR).2
    intro n e
    exact (coverIntertwiningRadicalInvariance F G S.P' S.U' S.V' p₁ S.iU' v₁ S.w S.radicalU
      S.radicalV.1.smooth S.radicalV.1.connectedSpace S.radicalV.1.isUnipotent E π σ hπ hσ jUS jVS
      hjUS hjVS K S.iwasawa (CT φ) hCT (parameterRestrict S.f lam) n e).1

end Langlands.Covering.CentralCover
