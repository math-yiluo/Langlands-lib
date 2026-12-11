import Langlands.Covering.CentralCoverFullBruhatTestPolynomial
import Langlands.Covering.CentralCoverSelectedBruhatPiece
import Langlands.Global.AdelicConvergentCuspidalTestExpansionStatement
import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.Global.AdelicStandardBruhatParameter
import Langlands.Global.AdelicSelectedBruhatGeometry
import Langlands.Group.RelativeWeylSolomonProof

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Multiplicative Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open StandardParabolicFamily EisensteinConstantTerm
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General.RationalPointFamily RealTorusSpace
open Langlands.Automorphic.GroupSchemeFunctions
  (innerAdelicPoint adelicDifferentialCommutator_of_smooth AdelicDifferentialCommutator)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I Q J : StandardIndex F G fam.i fam.ν}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  (hjI : IsUnipotentLift π σ _ jI)
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjJ : IsUnipotentLift π σ _ jJ)
  (s₀ : Multiplicative (RealCharacterDual F (fam.P J)) →ₜ* AdelicGroupPoints F (fam.P J))
  (s : Multiplicative (RealCharacterDual F (fam.P J)) →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

local notation "ML" => fam.M J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML G qL)
local notation "EL" => CoverPullback π iL
local notation "πL" => coverPullbackProjection π iL
local notation "σL" => coverPullbackRationalLift (π := π) qL hσ
local notation "liftL" => isRationalLift_coverPullback qL hσ
local notation "μL" => coverNormOneQuotientMeasure (coverPullback qL hπ) liftL
local notation "D" => RealCharacterDual F (fam.P J)
local notation "pair" => coverLeviTestPairing fam J hπ hσ
local notation "integrand" => coverLeviTestIntegrand fam J hσ
local notation "PI" => ComplexCharacterParameter F (fam.P I)
local notation "PJ" => ComplexCharacterParameter F (fam.P J)

section Piece

variable {I₁ J₁ : StandardIndex F G fam.i fam.ν} {w : normalizerPoints fam.i}
  (pc : StandardBruhatPiece fam I J I₁ J₁ w)
  (hK' : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
  [IsClosedImmersion (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I).hom.hom.left]
  [IsClosedImmersion (fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J).hom.hom.left]
  {jS : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)) →* E}
  {jT : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J)) →* E}
  (hjS : IsUnipotentLift π σ _ jS) (hjT : IsUnipotentLift π σ _ jT)

local notation "u′" => (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)
local notation "v′" => (fam.iU J₁ ≫ pc.target.inclusion ≫ fam.p J)
local notation "Inner" => intertwiningIntegrand hK' π σ (fam.iU I₁) v′ jT w.val
local notation "Pint" => intertwiningIntegral hK' π σ (fam.iU I₁) v′ jT w.val
local notation "μ" => intertwiningMeasure F (pc.source.inclusion ≫ fam.p I) (fam.iU I₁) v′
  (innerAdelicPoint F G w.val)

set_option maxHeartbeats 2300000 in
include hjI hjS hjT in
private theorem polynomial_at_full_target (ht : J₁ = J)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hmem : ∀ a, s₀ a ∈ fam.positiveSplitComponent J)
    (hlog : ∀ a : Multiplicative D, characterLog F (fam.P J) (s₀ a) = a.toAdd)
    (hproj : ∀ a, π (s a) = map F (fam.P J) G (fam.p J) (s₀ a))
    (φ : E → ℂ)
    (hφ : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ) :
    ∃ (S : Finset (ComplexCharacterParameter F (fam.P I₁))) (k : ℕ) (slope : PI →ₗ[ℂ] PJ)
      (offset : ComplexCharacterParameter F (fam.P I₁) → PJ),
      (∀ lam, fam.chamberEmbedding J (parameterRealPart F (fam.P J) (slope lam)) =
        relativeWeylRealCharacterAction fam.i (QuotientGroup.mk w)
          (fam.chamberEmbedding I (parameterRealPart F (fam.P I) lam))) ∧
      ∀ lam : PI,
        let f := coverSubgroupConstantTerm u′ jS φ
        let lam₁ := parameterRestrict pc.source.inclusion lam
        (∀ e, Integrable (Inner f lam₁ e) μ) →
        ∀ ψ : EL → ℂ, (∀ e, Integrable (integrand ψ e (Pint f lam₁)) μL) →
        ∀ a : D, aeval (leftTranslationEnd (s (ofAdd a)))
          (∏ ν ∈ S, (X - C (Complex.exp (complexParameterPairing F (fam.P J) (slope lam + offset ν) a))) ^
            (k + 1)) (pair ψ (Pint f lam₁)) = 0 := by
  subst J₁
  obtain ⟨S, k, hk⟩ := coverFullBruhatTestPolynomial hπ hσ pc hK' hjI hjS hjT s₀ s rho hsmooth hcalc
    hKmax hrho hmem hlog hproj φ hφ
  refine ⟨S, k, fullBruhatSlope pc, fullBruhatOffset pc, ?_, ?_⟩
  · exact fam.standardBruhatParameter I I₁ J pc.source.inclusion w pc.conjugation pc.target.projection
      pc.source.inclusion_comp pc.target.section_projection pc.weylLevi
  · intro lam f lam₁ hInner ψ hInt a
    simpa only [add_comm (fullBruhatSlope pc lam)] using hk lam hInner ψ hInt a

end Piece

variable (n : normalizerPoints fam.i)
  {jQ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU Q ≫ fam.p Q)) →* E}
  (hjQ : IsUnipotentLift π σ _ jQ)

local notation "wW" => (QuotientGroup.mk n : relativeWeylGroup fam.i)

/-- The selected constant term of the twisted target inducing datum. -/
def coverNestedIntertwinedTestInput (φ : E → ℂ) (lam : PI) : E → ℂ :=
  open Classical in
  if J ≤ Q then coverSubgroupConstantTerm (fam.iU J ≫ fam.p J) jJ
    (intertwiningIntegral hK π σ (fam.iU I) (fam.iU Q ≫ fam.p Q) jQ n.val φ lam)
  else 0

/-- The translation polynomial of the full-target terms other than the selected term. -/
def coverSelectedTestPolynomial (data : CompetingWeylExponents fam I J wW) (k : Fin data.size → ℕ)
    (lam : PI) (a : D) : ℂ[X] :=
  ∏ i : Fin data.size, (X - C (Complex.exp (complexParameterPairing F (fam.P J) (data.label i lam) a))) ^
    (k i + 1)

section Regular

variable [Mono fam.i.hom.hom.left] [Fintype (relativeWeylGroup fam.i)]
  [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)

local notation "r" => fam.rootPresentation I
set_option quotPrecheck false in
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
set_option quotPrecheck false in
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1

set_option maxHeartbeats 1600000 in
/-- The cuspidal tests of the regular covering Eisenstein constant term, after
subtraction of the selected nested intertwining term, satisfy one competing translation polynomial. -/
def CoverSelectedBruhatTestStatement : Prop :=
  have := hjI
  have := hjQ
  have := hjJ
  have := hKmin
  have := hN
  have := hrho
  have := ‹IsTopologicalGroup E›
  have := ‹Mono fam.i.hom.hom.left›
  have := ‹Fintype (relativeWeylGroup fam.i)›
  have := ‹Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left›
  (∀ α ∈ I.val, schemeWeylCharacterAction fam.i wW α ∈ Q.val) →
  (∀ α ∈ Q.val, schemeWeylCharacterAction fam.i wW⁻¹ α ∈ I.val) →
  IsMaximalCompactSubgroup F G K →
  (∀ a, s₀ a ∈ fam.positiveSplitComponent J) →
  (∀ a : Multiplicative D, characterLog F (fam.P J) (s₀ a) = a.toAdd) →
  (∀ a, π (s a) = map F (fam.P J) G (fam.p J) (s₀ a)) →
  ∀ φ : E → ℂ,
    IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    ∃ (R : ℝ) (data : CompetingWeylExponents fam I J wW) (m : Fin data.size → ℕ),
      ∀ lam : PI, ParabolicRootPresentation.IsRegularParameter r hA hT R lam →
      ∀ H : Subgroup (InfiniteAdelicGroupPoints F ML), CompactIwasawa.IsMaximalCompact H →
      ∀ ψ : EL → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
        (adelicDifferentialCommutator_of_smooth F ML (fam.leviSmooth J)) πL (σL).range H (rho.restrict qL) ψ →
      IsCoverCuspidal πL σL ψ →
      let ct := coverSubgroupConstantTerm (fam.iU J ≫ fam.p J) jJ (eisensteinSeries hK π σ φ lam)
      let rhs := coverNestedIntertwinedTestInput hK (π := π) (σ := σ) (jJ := jJ) n (jQ := jQ) φ lam
      (∀ e : E, Integrable (integrand ψ e ct) μL ∧ Integrable (integrand ψ e rhs) μL) ∧
      ∀ a : D, aeval (leftTranslationEnd (s (ofAdd a))) (coverSelectedTestPolynomial n data m lam a)
        (pair ψ ct - pair ψ rhs) = 0

set_option maxHeartbeats 6500000 in
theorem coverSelectedBruhatTest :
    CoverSelectedBruhatTestStatement hπ hσ hK hjI hjJ s₀ s rho hsmooth hcalc n hjQ hKmin hN hrho := by
  intro hIQ hQI hKmax hmem hlog hproj φ hφ
  classical
  obtain ⟨_, hFin, M, cs, hcs⟩ := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic
  let : Fintype (SimpleRoot fam.i fam.ν) := Fintype.ofFinite _
  let A := fam.simpleRootsOfIndex I
  let B := fam.simpleRootsOfIndex J
  have hA' : rootSet fam.i fam.ν A = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have hB' : rootSet fam.i fam.ν B = J.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)
  obtain ⟨lift, hlift, hLiftSelected, _⟩ :=
    fam.exists_standardBruhatRepresentatives cs A B I J n hcs hA' hB'
  let b : StandardBruhatConstantTermData fam I J := ⟨M, cs, hcs, lift, hlift⟩
  let W := b.Index
  let S (v : W) := (b.piece v).toConstantTermSummand hKmin
  choose jS hjS using fun v : W => (coverUnipotentLift F G (S v).U' ((S v).iU' ≫ (S v).f ≫ fam.p I)
    (S v).closedU (S v).radicalU.1.isUnipotent (by let := (S v).radicalU.1.smooth; infer_instance)
    E π σ hπ hσ).exists
  choose jT hjT using fun v : W => (coverUnipotentLift F G (S v).V' ((S v).iV' ≫ (S v).g' ≫ fam.p J)
    (S v).closedV (S v).radicalV.1.isUnipotent (S v).finiteTypeV' E π σ hπ hσ).exists
  let Pint (v : W) (lam : PI) := intertwiningIntegral (S v).iwasawa π σ (S v).iU'
    ((S v).iV' ≫ (S v).g' ≫ fam.p J) (jT v) (S v).w
    (coverSubgroupConstantTerm ((S v).iU' ≫ (S v).f ≫ fam.p I) (jS v) φ)
    (parameterRestrict (S v).f lam)
  let series (v : W) (lam : PI) := (S v).coverTerm π σ (jS v) (jT v) φ lam
  obtain ⟨Rexp, hexp⟩ := coverStandardBruhatTestExpansion hπ hσ rho hN hKmin b.piece
    hjI hjJ jS jT hjS hjT hrho φ b.isDoubleCosetRepresentatives hφ.2.1.1 hφ.1 hφ.2.2.2.2
  choose Rb hRb using fun v : W => coverBruhatPieceProperties r hA hT hK (S v) hπ hσ hjI hjJ
    (hjS v) (hjT v) rho hN hrho φ fam.connectedReductive (fam.isUnipotentRadical I)
    (fam.isCompatible J).parabolic (fam.isUnipotentRadical J) hφ.2.1.1 hφ.1 hφ.2.2.2.2
  let Full := {v : W // b.targetIndex v = J}
  let Comp := {v : Full // v.val.val ≠ wW}
  choose labels k slope offset hamb hPoly using fun v : Comp =>
    polynomial_at_full_target hπ hσ hjI s₀ s rho hsmooth hcalc (b.piece v.val.val)
      (b.sourceIwasawa hKmin v.val.val) (hjS v.val.val) (hjT v.val.val) v.val.property
      hKmax hrho hmem hlog hproj φ hφ
  let Ix := Σ v : Comp, {ν // ν ∈ labels v}
  let idx := Fintype.equivFin Ix
  let data : CompetingWeylExponents fam I J wW :=
    { size := Fintype.card Ix
      weyl := fun i => (idx.symm i).1.val.val.val
      linear := fun i => slope (idx.symm i).1
      offset := fun i => offset (idx.symm i).1 (idx.symm i).2.val
      competing := fun i => (idx.symm i).1.property
      positive := fun i α hα => by
        let w := (idx.symm i).1.val.val
        have hα' : α ∈ rootSet fam.i fam.ν A := hA'.symm ▸ hα
        obtain ⟨a, ha, rfl⟩ := hα'
        exact (hcs.2.2.1 w.val a).mp
          (((minimalityLengthCriterion_proof cs B A w.val).mp w.property).2 a ha)
      ambient := fun i lam => by
        have h := hamb (idx.symm i).1 lam
        rw [b.lift_spec] at h
        exact h }
  let BQ := fam.simpleRootsOfIndex Q
  have hC : rootSet fam.i fam.ν BQ = Q.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex Q)
  have hsel := selectedBruhatGeometry fam.i fam.ν cs hT hcs A BQ wW
    (by simpa only [hA', hC] using hIQ) (by simpa only [hA', hC] using hQI)
  have hidx : Function.Injective fam.indexOfSimpleRoots := fun A B h =>
    Finset.Subset.antisymm ((fam.indexOfSimpleRoots_le A B).mp h.le) ((fam.indexOfSimpleRoots_le B A).mp h.ge)
  have hJQiff : J ≤ Q ↔ B ⊆ BQ := by
    rw [← fam.indexOfSimpleRoots_le, fam.indexOfSimpleRoots_simpleRootsOfIndex,
      fam.indexOfSimpleRoots_simpleRootsOfIndex]
  have hTarget (v : W) (hv : v.val = wW) : b.targetIndex v = J ↔ J ≤ Q := by
    have hmin : IsMinimal cs B A wW := hv ▸ v.property
    change fam.indexOfSimpleRoots (intersectionSubset cs A B v.val⁻¹) = J ↔ J ≤ Q
    rw [hv, hJQiff, ← hsel.2.1 B hmin]
    exact ⟨fun h => hidx (h.trans (fam.indexOfSimpleRoots_simpleRootsOfIndex J).symm),
      fun h => (congrArg fam.indexOfSimpleRoots h).trans (fam.indexOfSimpleRoots_simpleRootsOfIndex J)⟩
  have hminQ := hsel.1 BQ subset_rfl
  have hQpiece := fam.standardBruhatPiece n cs A BQ hcs hminQ
  rw [hsel.2.2, (hsel.2.1 BQ hminQ).mpr subset_rfl,
    fam.indexOfSimpleRoots_simpleRootsOfIndex I, fam.indexOfSimpleRoots_simpleRootsOfIndex Q] at hQpiece
  let pcQ : StandardBruhatPiece fam I Q I Q n := hQpiece.some
  obtain ⟨Rs, hRs⟩ : ∃ Rs : ℝ, J ≤ Q →
      ∀ lam, ParabolicRootPresentation.IsRegularParameter r hA hT Rs lam →
        coverSubgroupConstantTerm (fam.iU J ≫ fam.p J) jJ
          (intertwiningIntegral hK π σ (fam.iU I) (fam.iU Q ≫ fam.p Q) jQ n.val φ lam) =
        coverStabilizerIntegral (fam.p I) (fam.p J) (fam.iU J) n.val (σ := σ) (jV := jJ)
          (parameterTwist hK π φ lam) := by
    by_cases hJQ : J ≤ Q
    · obtain ⟨Rs, hRs⟩ := coverSelectedBruhatPiece pcQ hK hKmin hπ hσ hjI hjQ hjJ rho hN hrho
        hJQ φ hφ.2.1.1 hφ.1 hφ.2.2.2.2
      exact ⟨Rs, fun _ => hRs⟩
    · exact ⟨0, fun h => (hJQ h).elim⟩
  let R := max (max Rexp (∑ v : W, |Rb v|)) Rs
  refine ⟨R, data, fun i => k (idx.symm i).1, ?_⟩
  intro lam hreg H hH ψ hψ hCusp ct rhs
  have hregExp := ParabolicRootPresentation.IsRegularParameter.mono r hA hT ((le_max_left _ _).trans (le_max_left _ _)) hreg
  have hregB (v : W) : ParabolicRootPresentation.IsRegularParameter r hA hT (Rb v) lam :=
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      (((le_abs_self (Rb v)).trans (Finset.single_le_sum (f := fun z => |Rb z|) (fun z _ => abs_nonneg _)
        (Finset.mem_univ v))).trans ((le_max_right _ _).trans (le_max_left _ _))) hreg
  obtain ⟨hFull, hTest⟩ := hexp lam hregExp
  have hTest' := hTest H hH ψ hψ hCusp
  have hInt (v : W) (e : E) : Integrable (integrand ψ e (series v lam)) μL := (hTest' e).1 v
  have hEqTest (e : E) : pair ψ ct e = ∑ v : W, pair ψ (series v lam) e := (hTest' e).2.2.2
  have hIdentity (e : E) : Integrable (integrand ψ e rhs) μL ∧
      ∑ v : {v : Full // v.val.val = wW}, pair ψ (series v.val.val lam) e = pair ψ rhs e := by
    by_cases hJQ : J ≤ Q
    · let v : W := ⟨wW, hsel.1 B (hJQiff.mp hJQ)⟩
      have hv : b.targetIndex v = J := (hTarget v rfl).mpr hJQ
      let v₀ : {v : Full // v.val.val = wW} := ⟨⟨v, hv⟩, rfl⟩
      have hLift : (S v).w = n.val := congrArg Subtype.val (hLiftSelected v rfl)
      have hSel := hRs hJQ lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
        (le_max_right _ _) hreg)
      have hR : rhs = series v lam := by
        simp only [rhs, coverNestedIntertwinedTestInput, hJQ, ite_true]
        have hF : series v lam = Pint v lam := hFull v hv
        rw [hSel, ← hLift, hF]
        exact funext fun e => ((hRb v lam (hregB v)).1 e).2.symm
      refine ⟨by rw [hR]; exact hInt v e, ?_⟩
      rw [Fintype.sum_eq_single v₀ (fun x hx =>
        (hx (Subtype.ext (Subtype.ext (Subtype.ext x.property)))).elim), hR]
    · have hR : rhs = 0 := by simp [rhs, coverNestedIntertwinedTestInput, hJQ]
      refine ⟨by rw [hR, map_zero]; exact integrable_zero _ _ _, ?_⟩
      rw [Finset.sum_eq_zero (fun v _ => (hJQ ((hTarget v.val.val v.property).mp v.val.property)).elim), hR]
      simp [coverLeviTestPairing]
  refine ⟨fun e => ⟨(hTest' e).2.2.1, (hIdentity e).1⟩, fun a => ?_⟩
  have hPair : pair ψ ct - pair ψ rhs = ∑ v : Comp, pair ψ (Pint v.val.val lam) := by
    funext e
    have hProper : ∑ v : {v : W // b.targetIndex v ≠ J}, pair ψ (series v.val lam) e = 0 :=
      Finset.sum_eq_zero (fun v _ => (hTest' e).2.1 v.val v.property)
    rw [Pi.sub_apply, hEqTest, ← Fintype.sum_subtype_add_sum_subtype (fun v : W => b.targetIndex v = J),
      hProper, add_zero, ← Fintype.sum_subtype_add_sum_subtype (fun v : Full => v.val.val = wW),
      (hIdentity e).2, add_sub_cancel_left, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun v _ => congrArg (fun f => pair ψ f e) (hFull v.val.val v.val.property))
  let q (v : Comp) : ℂ[X] := ∏ ν ∈ labels v,
    (X - C (Complex.exp (complexParameterPairing F (fam.P J) (slope v lam + offset v ν) a))) ^ (k v + 1)
  have hProd : coverSelectedTestPolynomial n data (fun i => k (idx.symm i).1) lam a = ∏ v, q v := by
    let factor (x : Ix) : ℂ[X] := (X - C (Complex.exp (complexParameterPairing F (fam.P J)
      (slope x.1 lam + offset x.1 x.2.val) a))) ^ (k x.1 + 1)
    change (∏ i, factor (idx.symm i)) = _
    rw [Equiv.prod_comp idx.symm factor, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact Finset.prod_coe_sort (labels v) (fun ν =>
      (X - C (Complex.exp (complexParameterPairing F (fam.P J) (slope v lam + offset v ν) a))) ^ (k v + 1))
  rw [hPair, hProd]
  exact Langlands.Global.aeval_prod_sum_eq_zero _ Finset.univ q _ fun v _ =>
    hPoly v lam (fun e => ((hRb v.val.val lam (hregB v.val.val)).1 e).1) ψ
      (fun e => hFull v.val.val v.val.property ▸ hInt v.val.val e) a

end Regular

end Langlands.Covering.CentralCover
