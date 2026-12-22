import Langlands.Endoscopy.GenericIntertwining.StandardTransport
import Langlands.Representation.Plancherel.DynamicCommonLeviContinuation
import Langlands.Representation.Plancherel.DynamicCommonLeviSquaredModulus
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Analysis.Local.QuotientFiberMass

/-! # The rational Weyl integral on the full domain of a common-Levi pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicOppositeCanonicalScalar
open StandardIntertwining OrderedSubgroupFactorization QuotientIntegration
open Aubert.General Induction HarmonicAnalysis

universe u v v'

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  dynamicOppositeCanonicalScalarSecondCountableTopology
  dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X

/-- The scale fixed by the two ambient compact-open normalizations on the
radical and the intersection gives mass one on the quotient patch. -/
theorem pairQuotient_mass (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) :
    pairQuotientMeasure K hK χ ψ (leftQuotientMap ((radical χ).subgroupOf (radical ψ)) ''
      {u : radical ψ | (u : Γ) ∈ K}) = 1 := by
  let J : OpenSubgroup (radical ψ) :=
    ⟨K.toSubgroup.subgroupOf (radical ψ), K.isOpen.preimage continuous_subtype_val⟩
  let : LocallyCompactSpace (radical ψ) := (radical_isClosed ψ).locallyCompactSpace
  let : SecondCountableTopology (radical ψ) :=
    TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set Γ)
  have hi : IsClosed ((radical χ).subgroupOf (radical ψ) : Set (radical ψ)) :=
    (radical_isClosed χ).preimage continuous_subtype_val
  have h := (pairQuotientMeasure_isCompatible K hK χ ψ).measure_openSubgroup_eq_mul hi J
  have h₁ : radicalHaar ψ K hK (J : Set (radical ψ)) = 1 :=
    Haar.subgroupCompactOpenHaar_mass K hK _ (radical_isClosed ψ)
  have h₂ : pairIntersectionHaar K hK χ ψ
      (J.toSubgroup.subgroupOf ((radical χ).subgroupOf (radical ψ)) : Set _) = 1 :=
    sourceIntersectionHaar_mass K hK _ _ (radical_isClosed χ) (radical_isClosed ψ)
  rw [h₁, h₂, one_mul] at h
  exact h.symm

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (C : CompactModel i)

include C in
/-- The common-Levi pair on the given maximal split torus satisfies the
modulus condition for the target-valued standard operator. -/
theorem pair_modulus (hχ : OnTorus i χ) (hψ : OnTorus i ψ)
    (he : Dynamic.centralizer χ = Dynamic.centralizer ψ) :
    SquaredModulusCompatibility (commonDecomposition ψ χ he) (radical_isClosed χ)
      (commonDecomposition ψ ψ rfl) (radical_isClosed ψ) := by
  obtain ⟨s, rfl⟩ := hχ
  obtain ⟨t, rfl⟩ := hψ
  exact squaredModulus_of_centralSplitTorusCharacter _ i s he t rfl
    centralSplitTorusCharacter C.level.reductive C.level.torus

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem parabolic_moved (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (g x : Γ) :
    x ∈ parabolic χ ↔ g * x * g⁻¹ ∈ parabolic (moved χ g) := by
  have h := Dynamic.mem_parabolic_conj χ g (x := x)
  simp only [constantPoint_self] at h
  exact h

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem radical_moved (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (g x : Γ) :
    x ∈ radical χ ↔ g * x * g⁻¹ ∈ radical (moved χ g) := by
  have h := Dynamic.mem_unipotent_conj χ g (x := x)
  simp only [constantPoint_self] at h
  exact h

namespace CompactModel

variable (a : Lift (datum χ) (datum ψ)) (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ)
    (B : SmoothRep.{0,u,v'} ℂ (datum ψ).M)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (datum χ).M V}
    (b : (a.act π).Equiv B.representation)
    [MeasurableSpace k] [BorelSpace k] (μ₀ : AdditiveHaarMeasure k)
    (J : ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a hχ hψ))
      (radical_isClosed (moved χ a.rep))).obj B).representation.IntertwiningMap
        ((DynamicNormalization.leviTwistedInductionFunctor
          (datum ψ).split (datum ψ).closed).obj B).representation)

set_option maxHeartbeats 180000

/-- Correct the Haar scale on the translated operator. -/
def weylStandard : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π)) :=
  ((μ₀.measure (𝒪[k] : Set k) ^ inversionDimension a).toReal : ℂ) •
    a.fromStandard (π := π) (A := B)
      (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a hχ hψ))
      (radical_isClosed (moved χ a.rep)) (parabolic_moved χ a.rep)
      (radical_moved χ a.rep)
      (radical_unimodular (moved χ a.rep) C.level.reductive) (radical_unimodular ψ C.level.reductive) b J

/-- The intrinsic coordinate formula follows from the common-Levi integral. -/
theorem integrates_weylStandard (T : C.IntegralLift)
    (hJ : ∀ f, StandardIntertwining.HasIntegral
      (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a hχ hψ))
      (radical_isClosed (moved χ a.rep)) (radical ψ) B
      (pairQuotientMeasure C.K C.compact (moved χ a.rep) ψ) f
      (Induction.eval (parabolic ψ) (leviInflatedInducingRepresentation
        (datum ψ).split (datum ψ).closed B) (J f))) :
    T.Integrates a hχ hψ μ₀ π (C.weylStandard a hχ hψ B b μ₀ J) := by
  let c := μ₀.measure (𝒪[k] : Set k) ^ inversionDimension a
  let : MeasurableSpace a.domain := borel _
  let : BorelSpace a.domain := ⟨rfl⟩
  obtain ⟨ν, hi, hm, hR⟩ := a.exists_realizes_fromStandard (π := π) (A := B)
    (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a hχ hψ))
    (radical_isClosed (moved χ a.rep)) (parabolic_moved χ a.rep)
    (radical_moved χ a.rep)
    (radical_unimodular (moved χ a.rep) C.level.reductive) (radical_unimodular ψ C.level.reductive) b J
    (pairQuotientMeasure C.K C.compact (moved χ a.rep) ψ)
    (pairQuotientMeasure_isCompatible C.K C.compact (moved χ a.rep) ψ).right_invariant C.K.toSubgroup
    (pairQuotient_mass C.K C.compact (moved χ a.rep) ψ) hJ c.toNNReal
  have hc : IsCompact (𝒪[k] : Set k) := IsNonarchimedeanLocalField.isCompact_closedBall k 1
  have hν : QuotientMass a C.K μ₀ ν :=
    ⟨hi, hm.trans (ENNReal.coe_toNNReal (ENNReal.pow_ne_top hc.measure_lt_top.ne))⟩
  exact (T.integrates_iff_realizes a hχ hψ μ₀ π _ ν hν).mpr hR

variable (A : SmoothRep.{0,u,v'} ℂ (levi ψ))
    (z : pairFullDomainRegion ψ C.K C.compact (moved χ a.rep)
      (centralizer_eq C.level a hχ hψ) ψ A)
    (e : (a.act π).Equiv (A.twist (parameterTransport ψ z.val).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters ψ) (parameterTransport ψ z.val))).representation)

/-- Use the full-domain standard intertwiner after translating by the lift,
with the change of measure from unit compact patch to the scalar Haar scale. -/
def weylPair : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π)) :=
  C.weylStandard a hχ hψ _ e μ₀
    (pairFamily ψ C.K C.compact (moved χ a.rep) (centralizer_eq C.level a hχ hψ) ψ rfl
      (pair_modulus C hχ hψ (centralizer_eq C.level a hχ hψ)) A z)

/-- Every vector of the actual pair operator satisfies the scalar-coordinate
formula, with the same scalar Haar measure in every coordinate. -/
theorem integrates_weylPair (T : C.IntegralLift) :
    T.Integrates a hχ hψ μ₀ π (C.weylPair a hχ hψ μ₀ A z e) :=
  C.integrates_weylStandard a hχ hψ _ e μ₀ _ T
    (pairFamily_spec ψ C.K C.compact (moved χ a.rep) (centralizer_eq C.level a hχ hψ) ψ rfl
      (pair_modulus C hχ hψ (centralizer_eq C.level a hχ hψ)) A z)

end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
