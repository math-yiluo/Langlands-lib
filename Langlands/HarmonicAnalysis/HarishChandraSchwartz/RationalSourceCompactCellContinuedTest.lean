import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCompactCellInducedCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCompactCellDualTest
import Langlands.Representation.Plancherel.DynamicOppositeContinuedTests
import Langlands.Representation.Plancherel.ActualCommonLeviTensor

/-! # The common-Levi weak coefficient test with the actual continued operator -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Plancherel.RationalDynamicSource

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar Jacquet
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction DynamicOppositeHermitianAdjunctionProof
open ActualCommonLeviTensor DynamicOppositeContinuedTests

private theorem integral_subgroupCompactOpenHaar_eq_subtype {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (U : Subgroup H)
    (hU : IsClosed (U : Set H)) {m : MeasurableSpace U} [hm : BorelSpace U]
    (f : U → ℂ) :
    (∫ u, f u ∂subgroupCompactOpenHaar K hK U hU) =
      (letI : MeasurableSpace U := Subtype.instMeasurableSpace
       letI : BorelSpace U := Subtype.borelSpace (U : Set H)
       ∫ u, f u ∂subgroupCompactOpenHaar K hK U hU) := by
  have he : m = (Subtype.instMeasurableSpace : MeasurableSpace U) :=
    hm.measurable_eq.trans (Subtype.borelSpace (U : Set H)).measurable_eq.symm
  subst m
  rfl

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
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel
  sourceGlobalPointMeasurable sourceGlobalPointBorel
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace3
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace4
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace5
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningMeasurableSpace6
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningBorelSpace6

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

local instance compactCellContinuedTestLeviLocallyCompact : LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace

local instance compactCellContinuedTestRadicalLocallyCompact : LocallyCompactSpace (radical χ) :=
  (radical_isClosed χ).locallyCompactSpace

local instance compactCellContinuedTestRadicalSecondCountable : SecondCountableTopology (radical χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical χ : Set (RationalPoint F G.X))

local instance compactCellContinuedTestOppositeRadicalSecondCountable :
    SecondCountableTopology (oppositeRadical χ) :=
  TopologicalSpace.Subtype.secondCountableTopology
    (oppositeRadical χ : Set (RationalPoint F G.X))

variable (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u}) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (hPK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hOppK : ∀ g : RationalPoint F G.X,
    ∃ p : oppositeParabolic χ, ∃ k : K,
      g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))

variable (p : ForwardContinuation χ hRefl hCST hG K hK hPK hOppK A.contragredient)
  {D : Set (unramifiedCharacters (normCharacters χ))}
  (hD : IsOpen D) (hne : D.Nonempty) (hDΩ : D ⊆ forwardFullDomainRegion χ K hK A.contragredient)
  (z : unramifiedCharacters (normCharacters χ)) (hz : z⁻¹ ∈ p.regularRegion)

local notation "d" => decomposition χ
local notation "d'" => oppositeDecomposition χ
local notation "hU" => radical_isClosed χ
local notation "hU'" => oppositeRadical_isClosed χ
local notation "B" => twistObject χ z A
local notation "I" => normalizedInductionFunctor d hU
local notation "ev" => eval (parabolic χ) (inducingRepresentation d hU B)
set_option quotPrecheck false in
local notation "evDual" => eval (parabolic χ) (inducingRepresentation d hU (B).contragredient)
local notation "Uo" => oppositeRadical χ
local notation "Ddual" => dualTwistEquiv χ z A
set_option quotPrecheck false in
local notation "Ldual" => normalizedInductionLeviEquiv d hU (radical_unimodular χ hG) (B).contragredient
local notation "Edual" => dualInductionEquiv χ hG χ rfl A z
set_option quotPrecheck false in
local notation "J" => forwardIntertwiner χ hRefl hCST hG K hK hPK hOppK
  A.contragredient p hD hne hDΩ ⟨z⁻¹, hz⟩

include hD hne hDΩ hz

/-- The value at the identity of the actual continued opposite operator on
smooth dual vectors, with the functional-preserving inverse twist. -/
def compactCellContinuedDualValue (ℓ : (I).obj (B).contragredient) : SmoothDual (B).representation :=
  (Ddual).symm (eval _ _ (J (Edual (Ldual ℓ))) 1)

set_option maxHeartbeats 4400000 in
/-- The actual continued dual opposite operator gives the identity-branch
weak coefficient on a dual test with nonzero value at the identity. -/
theorem exists_compactCellContinuedWeakTermTest
    (hB : (B).IsAdmissible) (ℓ₀ : SmoothDual (B).representation) (hℓ₀ : ℓ₀ ≠ 0)
    (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    (ξ : Multiplicative ℤ →* ℂˣ) (hunit : ∀ n, ‖(ξ n : ℂ)‖ = 1)
    (hξ : ∀ n (v₀ : B), (B).representation
      (zpowersHom _ (dynamicCocharPoint χ t) n) v₀ = (ξ n : ℂ) • v₀) :
    ∃ ℓ : (I).obj (B).contragredient,
      let ℓJ := compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz ℓ
      ℓJ ≠ 0 ∧ ∀ v : (I).obj B,
        weakPart (zpowersHom _ (dynamicCocharPoint χ t))
            (dynamicConstantTerm χ t (compactCellInducedCoefficient χ K hK B v ℓ)) =
          fun m => (gammaReal χ K hK : ℂ)⁻¹ * ℓJ.val ((B).representation m (ev v 1)) := by
  obtain ⟨ℓ, hs, hc, c, hc0, hconst⟩ := exists_compactCellDualTest χ K hK B hG ℓ₀
  let ℓJ := compactCellContinuedDualValue χ hRefl hCST hG K hK hPK hOppK A p hD hne hDΩ z hz ℓ
  let ℓ' := Edual (Ldual ℓ)
  have heval (g : RationalPoint F G.X) : eval _ _ ℓ' g = Ddual (evDual ℓ g) := rfl
  have hcs : HasCompactSupport (fun u : Uo => eval _ _ ℓ' (u : RationalPoint F G.X)) := by
    simp only [heval]
    exact hc.comp_left ((Ddual).map_zero)
  have hfull (v₀ : B) : ℓJ.val v₀ =
      ∫ u : Uo, (evDual ℓ (u : RationalPoint F G.X)).val v₀ ∂oppositeRadicalHaar χ K hK := by
    let L : A.contragredient →ₗ[ℂ] ℂ := (smoothBidual A.isSmooth (v₀ : A)).val
    have H := (forwardIntertwiner_compactTest χ hRefl hCST hG K hK hPK hOppK
      A.contragredient p hD hne hDΩ ⟨z⁻¹, hz⟩ ℓ' hcs L).2
    change (eval _ _ (J ℓ') 1).val v₀ = _ at H
    change (eval _ _ (J ℓ') 1).val v₀ = _
    rw [H]
    congr 1
  have hJ (v₀ : B) : ℓJ.val v₀ = (c : ℂ) * ℓ₀.val v₀ := by
    have hintegral := integral_subgroupCompactOpenHaar_eq_subtype K hK Uo hU'
      (fun u => (evDual ℓ (u : RationalPoint F G.X)).val v₀)
    exact (hfull v₀).trans (hintegral.trans (hconst v₀).2)
  refine ⟨ℓ, ?_, fun v => ?_⟩
  · intro h0
    change ℓJ = 0 at h0
    apply hℓ₀
    apply Subtype.ext
    apply LinearMap.ext
    intro v₀
    have hmul := hJ v₀
    rw [h0] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc0.ne')
  · exact weakDynamicConstantTerm_compactCellInducedCoefficient χ K hK B hG t ht hB v ℓ hs ℓJ
      (fun v₀ => (hconst v₀).1.trans (hJ v₀).symm) ξ hunit hξ

end Langlands.Plancherel.RationalDynamicSource
