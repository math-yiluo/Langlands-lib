import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCRoundTripVertices

/-! # Pullback of a density package and comparison of round-trip scalars -/

noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option hygiene false

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open UnramifiedOperatorFamily StandardIntertwining DynamicCommonLeviComposition
  DynamicCommonLeviCompact DynamicCommonLeviContinuation ActualCommonLeviTensor
  DynamicOppositeCanonicalScalar ActualCommonLeviV3 ActualCommonLeviCompactTensor
  DynamicCommonLeviPresentations

universe u uV

open DynamicOppositeStandardIntertwining RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

section PackageTransport

variable {H Q : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffine Q.X.left]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H} {ξ : cocharacterLattice S}
  {hRefl : RelativeRootReflectionExistenceStatement.{u}}
  {hCST : CentralSplitTorusCharacterStatement.{u}} {hH : IsConnectedReductive H}

local notation "ψ" => CommGroupScheme.groupHom ξ ≫ j
local notation "J₀" => parameterScheme ψ
local notation "XQ" => unramifiedCharacters (fun a => (rationalNormCharacters Q a).toMul)
local notation "RQ" => unramifiedRegularFunctions (fun a => (rationalNormCharacters Q a).toMul)

attribute [local instance] roundTripTopology₂

private theorem exists_transportedPackageFraction {B : SmoothRep.{0, u, uV} ℂ (levi ψ)}
    (P : DynamicInducedOrbit.DensityPackage j ξ hRefl hCST hH B) (e : J₀ ≅ Q)
    (hP : P.canonicalScalar ≠ 0) :
    ∃ a b c : RQ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      (∀ w : XQ, c.val w ≠ 0 → ∃ hw : rationalUnramifiedCharacterRestrict e.hom w ∈
          P.p.regularRegion ∩ P.q.regularRegion,
        P.p.continuedComposite P.q ⟨_, hw⟩ = (a.val w / b.val w) • LinearMap.id) ∧
      (∀ (w : XQ) {z : unramifiedCharacters (normCharacters ψ)}
        (hz : RationalFunctionRegularAt J₀ (parameterProjection_continuous ψ)
          (parameterScheme_isConnectedReductive ψ hH) (packageDensity P) z),
        rationalUnramifiedCharacterRestrict e.hom w = z → a.val w ≠ 0 →
        rationalValueAt (packageDensity P) hz =
          (RationalPlancherelDensity.plancherelDensityConstant j ξ P.K P.hK : ℂ) *
            (b.val w / a.val w)) := by
  obtain ⟨a, b, hb, _, hfrac, hcomp⟩ := package_compact_spec P
  have ha : a ≠ 0 := fun h => hP (by rw [hfrac, h, map_zero, zero_div])
  let _ : IsDomain (unramifiedRegularFunctions (normCharacters ψ)) :=
    rationalUnramifiedRegularFunctions_isDomain J₀ (parameterProjection_continuous ψ)
      (parameterScheme_isConnectedReductive ψ hH)
  let pull := rationalUnramifiedRegularFunctionsMap e.hom
  refine ⟨pull a, pull b, pull (P.p.denominator * P.q.denominator),
    rationalUnramifiedRegularFunctionsMap_iso_ne_zero e ha,
    rationalUnramifiedRegularFunctionsMap_iso_ne_zero e hb,
    rationalUnramifiedRegularFunctionsMap_iso_ne_zero e (mul_ne_zero
      (P.p.denominator_ne_zero (P.hneForward.mono P.hDForwardΩ))
      (P.q.denominator_ne_zero (P.hneReverse.mono P.hDReverseΩ))), ?_, ?_⟩
  · intro w hw
    let z := rationalUnramifiedCharacterRestrict e.hom w
    have hprod : P.p.denominator.val z * P.q.denominator.val z ≠ 0 := hw
    have hz := mul_ne_zero_iff.mp hprod
    exact ⟨hz, hcomp ⟨z, hz⟩⟩
  · intro w z hz he ha'
    subst z
    exact packageDensity_value_of_scalarFraction P hz hfrac ha'

/-- Transport the package fraction and its reciprocal density along a parameter isomorphism,
and compare its scalar with a second round trip on the common regular region. -/
theorem exists_scaledPackageFraction {B : SmoothRep.{0, u, uV} ℂ (levi ψ)}
    (P : DynamicInducedOrbit.DensityPackage j ξ hRefl hCST hH B) (e : J₀ ≅ Q)
    (hP : P.canonicalScalar ≠ 0) {Y : Type*} {D : Y → Prop} {lift : Y → XQ}
    {lower : Y → unramifiedCharacters (normCharacters ψ)}
    (hparam : ∀ z, rationalUnramifiedCharacterRestrict e.hom (lift z) = lower z)
    (hreg : ∀ z, D z → RationalFunctionRegularAt J₀ (parameterProjection_continuous ψ)
      (parameterScheme_isConnectedReductive ψ hH) (packageDensity P) (lower z))
    {V₁ V₂ : Set XQ} {scalar : XQ → ℂ → Prop}
    (hscale : ∃ t : ℝ≥0, 0 < t ∧ ∀ (w : XQ), w ∈ V₁ ∩ V₂ →
      ∀ hw : rationalUnramifiedCharacterRestrict e.hom w ∈ P.p.regularRegion ∩ P.q.regularRegion,
      ∀ si sj : ℂ, scalar w si → P.p.continuedComposite P.q ⟨_, hw⟩ = sj • LinearMap.id →
        si = (t : ℂ) * sj) :
    ∃ (a b c : RQ) (t : ℝ≥0), 0 < t ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      (∀ w : XQ, w ∈ V₁ → w ∈ V₂ → c.val w ≠ 0 → ∀ si : ℂ, scalar w si →
        si = (t : ℂ) * (a.val w / b.val w)) ∧
      (∀ z hz, a.val (lift z) ≠ 0 → rationalValueAt (packageDensity P) (hreg z hz) =
        (RationalPlancherelDensity.plancherelDensityConstant j ξ P.K P.hK : ℂ) *
          (b.val (lift z) / a.val (lift z))) := by
  obtain ⟨a, b, c, ha, hb, hc, hcomp, hdens⟩ := exists_transportedPackageFraction P e hP
  obtain ⟨t, ht, hcmp⟩ := hscale
  refine ⟨a, b, c, t, ht, ha, hb, hc, ?_, fun z hz => hdens (lift z) (hreg z hz) (hparam z)⟩
  intro w h₁ h₂ hw si hsi
  obtain ⟨h, hval⟩ := hcomp w hw
  exact hcmp w ⟨h₁, h₂⟩ h si _ hsi hval

end PackageTransport

end Langlands.HarishChandraSchwartz.WeakExpansion
