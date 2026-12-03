import Langlands.Global.AdelicIntrinsicRelativeEisenstein
import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicRelativeEisensteinShifts
import Langlands.Global.AdelicNestedSplitParameterRestriction
import Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayReduction
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicEisensteinPositiveParametersProof
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.AdelicParameterTwistAutomorphyReduction

/-! # The split-central exponent of a continued relative Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) (h : I ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)

attribute [local instance] isClosedImmersion_p

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P I
local notation "Q" => fam.P J
local notation "M" => fam.M J
local notation "Param" => ComplexCharacterParameter F P
local notation "low" => fam.intrinsicStandardFamily J
local notation "L" => fam.intrinsicStandardIndex J I h
local notation "r" => intrinsicRootPresentation (fam := fam) h
local notation "hA" => ((low).isCompatible L).splitComponent.1.1.1
local notation "hT" => (low).maximalSplit.isSplitSubtorus.1
local notation "split" => fun lam : Param => fam.nestedSplitParameter h (halfModulusParameter F P + lam)

/-- Continuation preserves the split-central exponent of a relative series. The exponent is
the restriction of the inducing half modulus plus the spectral parameter, and every
split-central exponent of a nonzero continued value agrees with this parameter. -/
def RelativeEisensteinSplitExponentStatement : Prop :=
  letI := (low).mono_i
  letI := @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
  letI := (r).mono_groupHom_f
  ∀ ψ : A → ℂ,
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) ψ →
    IsSplitComponentEquivariant (fam.p I) (fam.l I) ψ →
    ∀ (E : Param → A → ℂ) (D : Set Param),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R : ℝ, ∀ lam, (r).IsRegularParameter hA hT R (fam.intrinsicNestedParameterEquiv h lam) →
        E lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam)) →
      ∀ lam ∈ D,
      let aM := RestrictionSplitCentre.canonicalSubgroup F M
      let isExponent (x : ComplexCharacterParameter F Q) :=
        ∀ a ∈ aM, ∀ g, E lam
          (map F Q G (fam.p J) (map F M Q (fam.l J) a) * g) =
            parameterPower F Q x (map F M Q (fam.l J) a) * E lam g
      isExponent (split lam) ∧ (∀ x, isExponent x → E lam ≠ 0 → x = split lam)

set_option maxHeartbeats 2600000 in
theorem relativeEisensteinSplitExponent : t.RelativeEisensteinSplitExponentStatement h hK := by
  classical
  intro ψ hψ hψsplit E D hE hReg lam hlam
  let : Mono (r).data.i.hom.hom.left := (low).mono_i
  let : Fintype (relativeWeylGroup (r).data.i) :=
    @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
  let : Mono (CommGroupScheme.groupHom (r).data.f).hom.hom.left := (r).mono_groupHom_f
  let z (b : fam.positiveSplitComponent J) := map F Q G (fam.p J) b.val
  have hSeries (mu : Param) (b : fam.positiveSplitComponent J) (g : A) :
      let f := hK.parameterTwist ψ mu
      t.relativeEisensteinSeries f (z b * g) =
        parameterPower F Q (split mu) b.val * t.relativeEisensteinSeries f g := by
    intro f
    let c := fam.splitLift h b
    have hf := hK.isLeftInvariantUnder_parameterTwist (fam.iU I) (fam.l I)
      (fam.isUnipotentRadical I).1.isUnipotent hψ mu
    have hc (g' : A) :
        ψ (map F P G (fam.p I) c.val * g') =
          parameterPower F P (halfModulusParameter F P) c.val * ψ g' := by
      have he := congrFun (fam.splitComponentRepresentation_eq_of_isSplitComponentEquivariant I hψsplit c) g'
      change ψ (map F P G (fam.p I) c.val * g') = _ at he
      simpa only [zero_add, Pi.smul_apply, smul_eq_mul] using he
    have hAct : fam.unnormalizedAction J b f = parameterPower F Q (split mu) b.val • f := by
      rw [← fam.unnormalizedAction_splitLift h b, fam.parameterPower_nestedSplitParameter h]
      funext g'
      change hK.parameterTwist ψ mu (map F P G (fam.p I) c.val * g') =
        parameterPower F P (halfModulusParameter F P + mu) c.val *
          hK.parameterTwist ψ mu g'
      rw [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist, hc,
        hK.heightPower_map_mul, InducedInnerProductIntegrable.parameterPower_add]
      ring
    have he := congrFun (t.relativeEisensteinSeries_unnormalizedAction h hf b).1 g
    rw [hAct] at he
    unfold unnormalizedAction at he
    rw [← he]
    exact tsum_mul_left
  have hCov (b : fam.positiveSplitComponent J) (g : A) :
      E lam (z b * g) = parameterPower F Q (split lam) b.val * E lam g := by
    obtain ⟨R, hR⟩ := hReg
    obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv (low).connectedReductive ((low).isCompatible L).parabolic
    let eG := e.trans (fam.intrinsicNestedParameterEquiv h).symm
    let F' : Param → ℂ := fun mu => parameterPower F Q (split mu) b.val * E mu g
    have hEnt (n' : ℕ) (e' : (Fin n' → ℂ) ≃ₗ[ℂ] Param) :
        Differentiable ℂ (fun s => parameterPower F Q (split (e' s)) b.val) := by
      simpa only [map_add, LinearMap.comp_apply, LinearEquiv.coe_coe, add_comm] using
        differentiable_parameterPower_affine ((fam.nestedSplitParameter h).comp e'.toLinearMap)
          (fam.nestedSplitParameter h (halfModulusParameter F P)) b.val
    have hF : IsMeromorphicInCoordinatesOn F' D :=
      UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire hEnt (hE g)
    refine (hE (z b * g)).eqOn_of_eqOn_open hF eG ((r).isOpen_regularParameter_inCoordinates hA hT R e)
      ((r).nonempty_regularParameter_inCoordinates hA hT R e) (fun s hs => ?_) ⟨hlam, hlam⟩
    have hs' : (r).IsRegularParameter hA hT R (fam.intrinsicNestedParameterEquiv h (eG s)) := by
      simpa only [eG, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, mem_ofPred_eq] using hs.1
    change E (eG s) (z b * g) = F' (eG s)
    simpa only [F', hR (eG s) hs'] using hSeries (eG s) b g
  have hRep {a : AdelicGroupPoints F M} (ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F M) :
      map F M Q (fam.l J) a ∈ fam.positiveSplitComponent J := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup (fam.isCompatible J).splitComponent] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    refine ⟨b, hb, ?_⟩
    change map F (fam.A J).toGrp Q (fam.a J ≫ fam.l J) b =
      map F M Q (fam.l J) (map F (fam.A J).toGrp M (fam.a J) b)
    rw [map_comp_apply_of_hom]
  refine ⟨fun a ha g => hCov ⟨_, hRep ha⟩ g, fun x hx hn => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, E lam g ≠ 0 := by
    by_contra! hzero
    exact hn (funext hzero)
  let rQ : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  apply (eisensteinPositiveParameters F G Q M (fam.A J) (fam.p J) (fam.l J) (fam.a J) rQ).2
  funext b
  obtain ⟨s, hs, hsb⟩ := b.property
  let a := map F (fam.A J).toGrp M (fam.a J) s
  have ha : a ∈ RestrictionSplitCentre.canonicalSubgroup F M := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup (fam.isCompatible J).splitComponent]
    exact ⟨s, hs, rfl⟩
  have hab : map F M Q (fam.l J) a = b.val := by
    dsimp only [a]
    rw [← map_comp_apply_of_hom]
    exact hsb
  change parameterPower F Q x b.val = parameterPower F Q (split lam) b.val
  apply mul_right_cancel₀ hg
  rw [← hab, ← hx a ha g, hab]
  exact hCov b g

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
