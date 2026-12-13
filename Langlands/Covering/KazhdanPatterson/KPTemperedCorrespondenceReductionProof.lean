import Langlands.Covering.KazhdanPatterson.KPTemperedProductScalars
import Langlands.Covering.KazhdanPatterson.KPSteinbergFamilyExtension
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # The tempered correspondence from the discrete correspondence and induction -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open MeasureTheory Classification JacquetLanglands

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 6500000 in
set_option pp.maxSteps 350 in
theorem kpTemperedCorrespondenceReduction : KPTemperedCorrespondenceReductionStatement := by
  intro hMC hTC hProd hUnique hGLA hGLB F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc₀ ψ₀ hψ₀
  dsimp only
  intro D₀ ε ω ωt hg hp
  obtain ⟨hc, ψ, hψ, D, he, hD⟩ := exists_kpSteinbergFamily_extending hζ hn hA hH c hc₀ ψ₀ hψ₀ D₀
  subst ψ₀
  have heD := eq_of_heq hD
  subst D₀
  let K := fun j => steinbergKPCocycle (hc j) (ψ j) n hn hA H 0
  let G := fun j => (K j).pointwiseMul (determinantTwist H c)
  let ν := (determinantNorm F r).comp (projection (G r))
  let T := LocalFieldData.ofInstances F
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
  let : MeasurableSpace Q := borel Q
  let QL := GeneralLinear r F ⧸ Subgroup.center (GeneralLinear r F)
  let : MeasurableSpace QL := borel QL
  have hclass := hTC F n hζ hn hA H hH c hc ψ hψ D ε
  have hprod := hProd F n hζ hn hA H hH c hc ψ hψ D ε
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have hd := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r
  let twistCover := kpRealPowerTwist.{0,0,0} (inl (G r)) (projection (G r))
    (D r).continuous_projection (projection_inl (G r)) ε
  let z := (Subgroup.center (G r).Extension).subtype
  let centerTwist := fun s : ℝ => (kpRealPowerCharacter (projection (G r)) s).comp z * ωt
  have hcenter (s : ℝ) (a : Fˣ) :
      centerTwist s ⟨_, scalarPowerLift_mem_center (G r) n hA a⟩ =
        ((realPowerCharacter (determinantNorm F r) (n * s)).comp scalar * ω) a := by
    change kpRealPowerCharacter (projection (G r)) s (scalarPowerLift (G r) n a) *
      ωt ⟨_, scalarPowerLift_mem_center (G r) n hA a⟩ = _
    rw [kp_realPowerCharacter_scalarPowerLift, hp a]
    rfl
  constructor
  · rintro W _ _ π ⟨hi, ht, hω, B, V, hV, hM, ρ, ωρ, hρ, ⟨e⟩⟩
    have hB := CuspidalSupport.length_pos_of_pos B hr
    obtain ⟨b, hb⟩ := hGLB F r B V ρ W π (fun i => ⟨(hρ i).1, (hρ i).2.1⟩) hi ht ⟨e⟩
    let s : ℝ := b / n
    have hs : (n : ℝ) * -s = -b := by
      unfold s
      rw [mul_neg, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]
    let σ := fun i => realPowerTwist (determinantNorm F (B.size i)) (n * -s) (ρ i)
    let ωσ := fun i => (realPowerCharacter (determinantNorm F (B.size i)) (n * -s)).comp scalar * ωρ i
    have ha (i) : HasScalarCharacter (σ i) scalar (ωσ i) :=
      kp_scalarCharacter_realTwist (hρ i).2.2.1 _ _
    have hsi (i) : IsSquareIntegrable (σ i) := by
      unfold σ
      rw [hs]
      exact hb i
    choose πt hπt using fun i => kp_discrete_from_linear hζ H hH hn hA c hc ψ hψ D ε hMC
      (B.positive i) (σ i) (ωσ i) ((isIrreducible_twist_iff _ _).mpr (hρ i).1) (hsi i) (ha i)
      (kp_twisted_scalar_roots (G (B.size i)) (hρ i).2.2.2 (-s))
    have hirr := fun i => (hπt i).1.1
    let π' := realPowerTwist (determinantNorm F r) (n * -s) π
    have hi' : π'.IsIrreducible := (isIrreducible_twist_iff _ _).mpr hi
    let e' := (realPowerTwistEquiv (determinantNorm F r) (n * -s) e).trans
      (kpNormalizedProductTwistEquiv B (n * -s) ρ)
    have heω := kp_scalarCharacter_unique hi' (kp_scalarCharacter_realTwist hω (determinantNorm F r) (n * -s))
      ((LocalFieldData.hasScalarCharacter_normalizedProductInduced T B ha).of_injective
        e'.toIntertwiningMap e'.injective)
    have hscalar (a : Fˣ) : (centerTwist (-s) ⟨_, scalarPowerLift_mem_center (G r) n hA a⟩ : ℂ) =
        ∏ i, kpBlockScalar (K := K) (H := H) (c := c) (D := D) (ε := ε) B πt a i := by
      rw [hcenter, heω]
      exact kp_tempered_block_scalars (K := K) (H := H) (c := c) (D := D) (ε := ε)
        hA B πt hirr ωσ (fun i => (hπt i).2.2) a
    have hgen (a) : centerTwist (-s) ⟨_, (G r).inl_mem_center a⟩ = ε.val a := by
      change kpRealPowerCharacter (projection (G r)) (-s) (inl (G r) a) *
        ωt ⟨_, (G r).inl_mem_center a⟩ = _
      rw [kpRealPowerCharacter_coefficient _ _ (projection_inl (G r)), one_mul, hg]
    obtain ⟨m, hm⟩ := kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hr B
    obtain ⟨P, hP⟩ := IsKPInducedProduct.exists_of_blockScalar (hB := hB) (hn := hn) (hA := hA)
      (K := K) (H := H) (c := c) (D := D) (ε := ε) (B := B) (π := πt) (ω := centerTwist (-s)) m hm hr hirr hskew hrad hd hgen hscalar
    obtain ⟨hiP, htP⟩ := hclass.1 r B hB πt _ P (fun i => (hπt i).1) hP
    have hl := (hprod r B hB πt V σ _ P W π' (fun i => (hπt i).2.1) hP ⟨e'⟩ hiP hi').realTwist s
    unfold π' at hl
    rw [mul_neg, realPowerTwist_cancel_neg] at hl
    let L := (twistCover s).obj P
    have hcL : HasScalarCharacter L.obj.representation z ωt :=
      kp_scalarCharacter_untwist ν s (π := P.obj.representation) hP.hasScalarCharacter
    refine ⟨L, ⟨(isIrreducible_twist_iff _ _).mpr hiP, ?_, hcL⟩, hl, ?_⟩
    · exact fun μ _ => ⟨(TemperedExponentData.ofTempered (ν := ν) (htP μ)).shift s⟩
    · intro L' hL' hl'
      exact hUnique F n hζ hn hA H hH r hr c (hc r) (ψ r) (hψ r) (D r) ε ωt L L' W π
        hcL hL'.2.2 hl hl'
  · rintro L ⟨hi, ht, hω⟩
    let : Nontrivial L.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G r).Extension)
      L.obj.representation.asModule
    obtain ⟨s, hs⟩ := kp_exists_tempered_twist hr hA (D r) L.obj.representation ht
    let P := (twistCover (-s)).obj L
    have hiP : P.obj.IsIrreducible := (isIrreducible_twist_iff _ _).mpr hi
    obtain ⟨B, hB, πt, Ω, hπt, hP⟩ := hclass.2.1 r hr P ⟨hiP, hs⟩
    have hΩ : Ω = centerTwist (-s) := kp_scalarCharacter_unique hiP hP.hasScalarCharacter
      (kp_scalarCharacter_realTwist hω ν (-s))
    subst Ω
    choose V hV hM σ ωσ hσ using fun i => kp_discrete_from_cover hζ H hH hn hA c hc ψ hψ D ε
      hMC (B.positive i) (πt i) (hπt i)
    let π := T.normalizedProductInduced B σ
    obtain ⟨hiπ, htπ⟩ := hGLA F r B V σ (fun i => ⟨(hσ i).1, (hσ i).2.1⟩)
    have hirr := fun i => (hπt i).1
    obtain ⟨m, hm⟩ := kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hr B
    have hscalar := (hP.blockScalar m hm hr hirr hskew hrad hd).2
    have heω : (∏ i, ωσ i) = (realPowerCharacter (determinantNorm F r) (-(n * s))).comp scalar * ω := by
      apply MonoidHom.ext
      intro a
      apply Units.ext
      rw [← mul_neg, ← hcenter, hscalar]
      exact kp_tempered_block_scalars (K := K) (H := H) (c := c) (D := D) (ε := ε)
        hA B πt hirr ωσ (fun i => (hσ i).2.2.2.2.2) a
    have hπω := LocalFieldData.hasScalarCharacter_normalizedProductInduced T B
      (fun i => (hσ i).2.2.1)
    rw [heω] at hπω
    have hl := (hprod r B hB πt V σ _ P _ π (fun i => (hσ i).2.2.2.2.1) hP
      ⟨Representation.Equiv.refl π⟩ hiP hiπ).realTwist s
    change IsKPCharacterLift hn (K r) H c (D r) ε
      (realPowerTwist ν s (realPowerTwist ν (-s) L.obj.representation))
      (realPowerTwist (determinantNorm F r) (n * s) π) at hl
    rw [realPowerTwist_cancel_neg] at hl
    refine ⟨_, _, _, realPowerTwist (determinantNorm F r) (n * s) π,
      ⟨(isIrreducible_twist_iff _ _).mpr hiπ, ?_, kp_scalarCharacter_untwist _ _ hπω, ?_⟩, hl⟩
    · exact fun μ _ => ⟨(TemperedExponentData.ofTempered (ν := determinantNorm F r) (htπ μ)).shift (n * s)⟩
    · refine ⟨B, V, hV, hM, fun i => realPowerTwist (determinantNorm F (B.size i)) (n * s) (σ i),
        fun i => (realPowerCharacter (determinantNorm F (B.size i)) (n * s)).comp scalar * ωσ i,
        ?_, ⟨kpNormalizedProductTwistEquiv B (n * s) σ⟩⟩
      intro i
      exact ⟨(isIrreducible_twist_iff _ _).mpr (hσ i).1,
        (hσ i).2.1.isEssentiallySquareIntegrable.realPowerTwist _,
        kp_scalarCharacter_realTwist (hσ i).2.2.1 _ _,
        kp_twisted_scalar_roots (G (B.size i)) (hσ i).2.2.2.1 s⟩

end Langlands.KazhdanPatterson
