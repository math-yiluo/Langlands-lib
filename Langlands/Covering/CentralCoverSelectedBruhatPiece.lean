import Langlands.Covering.CentralCoverStabilizerTransitivity
import Langlands.Covering.CentralCoverStandardBruhatTestExpansion
import Langlands.Covering.CentralCoverConstantTermIdentitySummand
import Langlands.Covering.CentralCoverFullBruhatExponents
import Langlands.Global.AdelicEisensteinStandardizationReduction

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open StandardParabolicFamily EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}
  {I Q J : StandardIndex F G fam.i fam.ν} {n : normalizerPoints fam.i}
  (pcQ : StandardBruhatPiece fam I Q I Q n)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
  StandardParabolicFamily.affineP StandardParabolicFamily.affineU

local notation "u[" X "]" => (fam.iU X ≫ fam.p X)
local notation "V[" X "]" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u[X])
local notation "Γ[" X "]" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range u[X])
local notation "wA" => innerAdelicPoint F G n.val

include pcQ in
private theorem selectedRationalDecomposition (hJQ : J ≤ Q) :
    ∀ δ ∈ Γ[J], ∃ a ∈ stabilizerRationalSubgroup F (fam.p I) u[J] wA,
      ∃ t : V[Q], t ∈ Γ[Q] ∧ δ.val = a.val * t.val := by
  have hNQ := (fam.isUnipotentRadical Q).1.isNormal
  have hle := fam.radical_le_of_le hJQ
  intro δ hδ
  have hδr : δ.val ∈ rationalImage F u[J] := (mem_rationalSubgroup_range_iff _ δ).mp hδ
  have hδQ : δ.val ∈ rationalImage F (pcQ.target.inclusion ≫ fam.p Q) := by
    refine rationalImage_le_of_range_le u[J] _ ?_ hδr
    rw [pcQ.target.inclusion_comp]
    exact (SubgroupFunctor.range_le_of_factor (fam.iU J) rfl).trans ((fam.le_iff_range_le J Q).mp hJQ)
  rw [pcQ.geometry.rationalImage_right] at hδQ
  obtain ⟨a, ha, v, hv, hav⟩ := exists_mul_of_mem_sup
    (A := rationalImage F (fam.p Q) ⊓ (rationalImage F (fam.p I)).map (MulAut.conj wA).toMonoidHom)
    (V := rationalImage F u[Q])
    (fun a ha v hv => conj_mem_rationalImage (fam.p Q) (fam.iU Q) hNQ ha.1 hv) hδQ
  have hvJ : v ∈ rationalImage F u[J] := rationalImage_le_of_range_le _ _ hle hv
  have haJ : a ∈ rationalImage F u[J] := by
    rw [show a = δ.val * v⁻¹ by rw [hav, mul_inv_cancel_right]]
    exact mul_mem hδr (inv_mem hvJ)
  let a' : V[J] := ⟨a, rationalImage_le_adelicPoints _ haJ⟩
  let t : V[Q] := ⟨v, rationalImage_le_adelicPoints _ hv⟩
  refine ⟨a', ?_, t, (mem_rationalSubgroup_range_iff _ t).mpr hv, hav⟩
  rw [mem_stabilizerRationalSubgroup_iff]
  exact ⟨(mem_rationalSubgroup_range_iff _ a').mpr haJ, (mem_map_conj_iff _ _ _).mp ha.2⟩

variable [Mono fam.i.hom.hom.left] [Fintype (relativeWeylGroup fam.i)]
  [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E} (hjI : IsUnipotentLift π σ _ jI)
  {jQ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU Q ≫ fam.p Q)) →* E}
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjQ : IsUnipotentLift π σ _ jQ) (hjJ : IsUnipotentLift π σ _ jJ)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)

local notation "SQ" => (pcQ.toConstantTermSummand hKmin)
local notation "r" => fam.rootPresentation I
set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

set_option maxHeartbeats 1500000 in
/-- The stabilizer integral for the selected representative along `J`
is the constant term of the raw intertwining integral for the associated
parabolics `(I, Q)`. -/
def CoverSelectedBruhatPieceStatement : Prop :=
  have := pcQ
  have := hKmin
  have := hπ
  have := hσ
  have := hjI
  have := hjQ
  have := hjJ
  have := hN
  have := hrho
  have := ‹IsTopologicalGroup E›
  have := ‹Mono fam.i.hom.hom.left›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  J ≤ Q → ∀ φ : E → ℂ, Continuous φ →
    IsLeftInvariantUnder (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI) φ → HasModerateGrowth rho π φ →
    ∃ R : ℝ, ∀ lam, ParabolicRootPresentation.IsRegularParameter r hA hT R lam →
      coverSubgroupConstantTerm u[J] jJ (intertwiningIntegral hK π σ (fam.iU I) u[Q] jQ n.val φ lam) =
        coverStabilizerIntegral (fam.p I) (fam.p J) (fam.iU J) n.val (σ := σ) (jV := jJ)
          (parameterTwist hK π φ lam)

set_option maxHeartbeats 6000000 in
theorem coverSelectedBruhatPiece : CoverSelectedBruhatPieceStatement pcQ hK hKmin hπ hσ hjI hjQ hjJ
    rho hN hrho := by
  intro hJQ φ hφc hφ hφgrowth
  classical
  let hG := fam.connectedReductive
  let hU := fam.isUnipotentRadical I
  let hV := fam.isUnipotentRadical Q
  let hl := (fam.isCompatible I).levi
  let : Smooth G.X.hom := hG.smooth
  let sQ := SQ
  let := sQ.closedU
  let := sQ.closedV
  obtain ⟨jSQ, hjSQ⟩ := (coverUnipotentLift F G sQ.U' (sQ.iU' ≫ sQ.f ≫ fam.p I) sQ.closedU
    sQ.radicalU.1.isUnipotent (by let := sQ.radicalU.1.smooth; infer_instance) E π σ hπ hσ).exists
  obtain ⟨jTQ, hjTQ⟩ := (coverUnipotentLift F G sQ.V' (sQ.iV' ≫ sQ.g' ≫ fam.p Q) sQ.closedV
    sQ.radicalV.1.isUnipotent sQ.finiteTypeV' E π σ hπ hσ).exists
  obtain ⟨RQ, hRQ⟩ := coverBruhatPieceProperties r hA hT hK sQ hπ hσ hjI hjQ hjSQ hjTQ rho hN hrho φ
    hG hU (fam.isCompatible Q).parabolic hV hφc hφ hφgrowth
  obtain ⟨ψ, hψinv, hψgrowth, hψnorm⟩ := exists_moderateGrowth_normMajorant hπ.surjective hφgrowth hφ
  rw [map_parabolicCoverSubgroup (fam.iU I) (fam.l I) hσ hjI] at hψinv
  obtain ⟨Ra, hRa⟩ := eisensteinGlobalMajorant F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT hG hU hK rho hN hrho ψ hψinv hψgrowth
  refine ⟨max Ra RQ, fun lam hreg => ?_⟩
  obtain ⟨b, d, hb, hb₀, hd, hBd⟩ := hRa lam (ParabolicRootPresentation.IsRegularParameter.mono
    r hA hT (le_max_left _ _) hreg)
  have hPq := hRQ lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
    (le_max_right _ _) hreg)
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ := hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦP (a : rationalSubgroup F G) (ha : a.val ∈ rationalImage F (fam.p I)) (e : E) :
      Φ (σ a * e) = Φ e := parameterTwist_rational_mul hK hσ hjI hφ hl hU lam a ha e
  let W (e : E) := adelicHeight F G rho (π e) ^ d
  have hW : Continuous W :=
    ((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous).rpow_const fun _ => Or.inr hd
  have hbound (c : ParabolicRationalCosets F (fam.p I)) (e : E) : ‖Φ (σ c.out * e)‖ ≤ b c * W e := by
    simp only [Φ, parameterTwist, norm_mul, map_mul]
    refine (mul_le_mul_of_nonneg_right (hψnorm (σ c.out * e)) (norm_nonneg _)).trans ?_
    rw [map_mul, hσ]
    simpa only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist, norm_mul, W] using hBd (π e) c
  have hS := continuous_coverStabilizerCosetSum (fam.p I) u[Q] n.val hjQ Φ hΦP hΦc b hb hb₀ W hW hbound
  have hint (X : StandardIndex F G fam.i fam.ν) {jX : V[X] →* E} (hjX : IsUnipotentLift π σ _ jX) :
      ∀ e, Integrable (coverStabilizerIntegrand (fam.p I) u[X] σ jX n.val Φ e)
        (stabilizerMeasure F (fam.p I) u[X] wA) := by
    let hX := (fam.isUnipotentRadical X).1
    obtain ⟨B, hB, hB₀, hBb⟩ := coverEisensteinStabilizerMajorant (fam.p I) u[X] n.val hσ hjX
      hX.smooth hX.connectedSpace hX.isUnipotent hl hU hK rho hN φ ψ hψnorm hψinv lam b d hb hb₀ hd hBd
    exact (coverStabilizerContinuity (fam.p I) u[X] n.val hπ hjX Φ hΦc hΦP B W hB hB₀ hW hBb).1
  have hle := fam.radical_le_of_le hJQ
  have hn := fam.radical_isNormalizedBy_of_le hJQ
  let : LocallyOfFiniteType (fam.U Q).X.hom := (show IsClosedSubgroup u[Q] from fam.closedU Q).locallyOfFiniteType
  have hcompat (a : V[Q]) : jQ a = jJ (AdelicSubgroupPoints.adelicInclusion F G hle a) := by
    have hlift := unipotentLift_eq_of_le hπ u[Q] hV.1.isUnipotent
      (hle _) hjQ.lift hjJ.lift
    exact DFunLike.congr_fun hlift a
  have hTrans := coverStabilizerIntegralTransitivity (fam.p I) (fam.p Q) (fam.p J) (fam.iU Q) (fam.iU J) n.val
    (π := π) (σ := σ) (fam.compactSpace_radicalRationalQuotient Q) (fam.compactSpace_radicalRationalQuotient J)
    jQ jJ hjQ hjJ hle hn hcompat (selectedRationalDecomposition pcQ hJQ) Φ hΦc hΦP hS (hint Q hjQ) (hint J hjJ)
  have hp := pcQ.source.inclusion_comp
  have hv : fam.iU Q ≫ pcQ.target.inclusion ≫ fam.p Q = u[Q] := by rw [pcQ.target.inclusion_comp]
  have hlam : parameterRestrict pcQ.source.inclusion lam = lam := by
    have he : pcQ.source.inclusion = 𝟙 (fam.P I) := by
      apply Grp.hom_ext
      apply Over.OverMorphism.ext
      apply (cancel_mono (fam.p I).hom.hom.left).mp
      have he := congrArg (fun f : fam.P I ⟶ G => f.hom.hom.left) hp
      simpa only [Grp.comp_hom_hom, Over.comp_left, Grp.id_hom_hom, Over.id_left, Category.id_comp] using he
    rw [he, parameterRestrict_id]
    rfl
  let : IsClosedImmersion (fam.iU I ≫ pcQ.source.inclusion ≫ fam.p I).hom.hom.left := by
    rw [hp]
    exact fam.closedU I
  let : IsClosedImmersion (fam.iU Q ≫ pcQ.target.inclusion ≫ fam.p Q).hom.hom.left := by
    rw [hv]
    exact fam.closedU Q
  obtain ⟨uI, vQ, huI, hvQ, hEq⟩ := exists_coverIntertwiningConstantTerm_congr
    (p₀ := pcQ.source.inclusion ≫ fam.p I) (j₀ := fam.iU Q ≫ pcQ.target.inclusion ≫ fam.p Q) (fam.iU I)
    sQ.iwasawa hK n.val hp hv jSQ jTQ hjSQ hjTQ
  let : LocallyOfFiniteType (fam.U I).X.hom := (show IsClosedSubgroup u[I] from fam.closedU I).locallyOfFiniteType
  have hu : uI = jI := by
    have he := unipotentLift_eq_of_le hπ u[I] hU.1.isUnipotent le_rfl huI.lift hjI.lift
    exact he.trans (MonoidHom.ext fun _ => rfl)
  have hv' : vQ = jQ := by
    have he := unipotentLift_eq_of_le hπ u[Q] hV.1.isUnipotent le_rfl hvQ.lift hjQ.lift
    exact he.trans (MonoidHom.ext fun _ => rfl)
  let := fam.compactSpace_radicalRationalQuotient I
  have hCT : coverSubgroupConstantTerm u[I] uI φ = φ := by
    apply coverSubgroupConstantTerm_eq_self
    intro a e
    rw [hu]
    exact hφ _ (Subgroup.mem_sup_left ⟨a, rfl⟩) e
  have hQeq : intertwiningIntegral hK π σ (fam.iU I) u[Q] jQ n.val φ lam =
      coverStabilizerIntegral (fam.p I) (fam.p Q) (fam.iU Q) n.val (σ := σ) (jV := jQ) Φ := by
    have h := (hEq φ lam).1
    rw [hCT, hv'] at h
    rw [← h]
    funext e
    rw [← hlam]
    exact (hPq.1 e).2
  rw [hQeq, hTrans]

end Langlands.Covering.CentralCover
