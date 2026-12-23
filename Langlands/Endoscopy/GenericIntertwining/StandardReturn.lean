import Langlands.Endoscopy.GenericIntertwining.CommonTarget
import Langlands.Endoscopy.GenericIntertwining.StandardPair

/-! # Common-Levi operators with both parabolics translated -/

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

set_option maxHeartbeats 120000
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

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ α ψ₂ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable (a : Lift (datum χ) (datum ψ)) (b : Lift (datum ψ) (datum ξ))
    {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    (hψ₂ : Dynamic.centralizer ψ₂ = Dynamic.centralizer ψ)
    (hb : moved ξ b.rep⁻¹ = ψ₂)

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem parabolic_conj {g : Γ} (h : moved χ g = α) (x : Γ) :
    x ∈ parabolic χ ↔ g * x * g⁻¹ ∈ parabolic α := by
  subst α
  simpa only [constantPoint_self] using Dynamic.mem_parabolic_conj χ g (x := x)

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem radical_conj {g : Γ} (h : moved χ g = α) (x : Γ) :
    x ∈ radical χ ↔ g * x * g⁻¹ ∈ radical α := by
  subst α
  simpa only [constantPoint_self] using Dynamic.mem_unipotent_conj χ g (x := x)

include hb in
omit [LocallyOfFiniteType G.X.hom] in
private theorem move_back : moved ψ₂ b.rep = ξ := by
  rw [← hb, ← moved_mul, mul_inv_cancel]
  simp only [moved, innerIso_one_hom, Category.comp_id]

namespace CompactModel

variable (C : CompactModel i) (hα : Dynamic.centralizer α = Dynamic.centralizer ψ)
    (ha : moved χ a.rep = α) (hαT : OnTorus i α) (hψ₂T : OnTorus i ψ₂)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (datum χ).M V}
    [MeasurableSpace k] [BorelSpace k] (μ₀ : AdditiveHaarMeasure k)

include C hαT hψ₂T in
omit [MeasurableSpace k] [BorelSpace k] in
private theorem common_modulus :
    SquaredModulusCompatibility (commonDecomposition ψ α hα) (radical_isClosed α)
      (commonDecomposition ψ ψ₂ hψ₂) (radical_isClosed ψ₂) := by
  obtain ⟨s, rfl⟩ := hαT
  obtain ⟨t, rfl⟩ := hψ₂T
  exact squaredModulus_of_centralSplitTorusCharacter ψ i s hα t hψ₂
    centralSplitTorusCharacter C.level.reductive C.level.torus

set_option maxHeartbeats 180000

variable (B : SmoothRep.{0,u,v'} ℂ (levi ψ)) (e : (a.act π).Equiv B.representation)
    (J : ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition ψ α hα) (radical_isClosed α)).obj B).representation.IntertwiningMap
        ((DynamicNormalization.leviTwistedInductionFunctor
          (commonDecomposition ψ ψ₂ hψ₂) (radical_isClosed ψ₂)).obj B).representation)

/-- Translate a standard operator from `α` to `ψ₂` to the original source and
final target, at the scalar Haar scale for `w`. -/
def returnStandard (ha : moved χ a.rep = α) :
    ((datum χ).ind π).IntertwiningMap ((datum ξ).ind (w.act π)) :=
  p.returnStandard (π := π) (A := B)
    (commonDecomposition ψ α hα) (radical_isClosed α)
    (commonDecomposition ψ ψ₂ hψ₂) (radical_isClosed ψ₂)
    (parabolic_conj ha) (radical_conj ha)
    (parabolic_conj (move_back b hb)) (radical_conj (move_back b hb))
    (radical_unimodular α C.level.reductive) (radical_unimodular ψ₂ C.level.reductive) e J
    (μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w).toNNReal

/-- The final quotient formula in scalar coordinates. -/
theorem integrates_returnStandard (T : C.IntegralLift) (hK : b.rep ∈ C.K)
    (hw : OnTorus i (moved χ w.rep)) (hξ : OnTorus i ξ)
    (hJ : ∀ f, StandardIntertwining.HasIntegral (commonDecomposition ψ α hα)
      (radical_isClosed α) (radical ψ₂) B (pairQuotientMeasure C.K C.compact α ψ₂) f
      (Induction.eval (parabolic ψ₂) (leviInflatedInducingRepresentation
        (commonDecomposition ψ ψ₂ hψ₂) (radical_isClosed ψ₂) B) (J f))) :
    T.Integrates w hw hξ μ₀ π (C.returnStandard a b p hψ₂ hb hα μ₀ B e J ha) := by
  let c := μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w
  let : MeasurableSpace w.domain := borel _
  let : BorelSpace w.domain := ⟨rfl⟩
  obtain ⟨ν, hi, hm, hR⟩ := p.exists_realizes_returnStandard (π := π) (A := B)
    (commonDecomposition ψ α hα) (radical_isClosed α)
    (commonDecomposition ψ ψ₂ hψ₂) (radical_isClosed ψ₂)
    (parabolic_conj ha) (radical_conj ha)
    (parabolic_conj (move_back b hb)) (radical_conj (move_back b hb))
    (radical_unimodular α C.level.reductive) (radical_unimodular ψ₂ C.level.reductive) e J c.toNNReal
    (pairQuotientMeasure C.K C.compact α ψ₂) (pairQuotientMeasure_isCompatible C.K C.compact α ψ₂).right_invariant
    C.K.toSubgroup hK (pairQuotient_mass C.K C.compact α ψ₂) hJ
  have hc : IsCompact (𝒪[k] : Set k) := IsNonarchimedeanLocalField.isCompact_closedBall k 1
  have hν : QuotientMass w C.K μ₀ ν :=
    ⟨hi, hm.trans (ENNReal.coe_toNNReal (ENNReal.pow_ne_top hc.measure_lt_top.ne))⟩
  exact (T.integrates_iff_realizes w hw hξ μ₀ π _ ν hν).mpr hR

variable (A : SmoothRep.{0,u,v'} ℂ (levi ψ))
    (z : pairFullDomainRegion ψ C.K C.compact α hα ψ₂ A)
    (ε : (a.act π).Equiv (A.twist (parameterTransport ψ z.val).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters ψ) (parameterTransport ψ z.val))).representation)

/-- Use the actual full-domain pair operator at the middle Levi and return
to the original induction spaces with the correction for `w`. -/
def returnPair : ((datum χ).ind π).IntertwiningMap ((datum ξ).ind (w.act π)) :=
  C.returnStandard a b p hψ₂ hb hα μ₀ _ ε
    (pairFamily ψ C.K C.compact α hα ψ₂ hψ₂
      (common_modulus hψ₂ C hα hαT hψ₂T) A z) ha

/-- The returned pair operator satisfies the intrinsic coordinate formula
at every parameter in the full domain. -/
theorem integrates_returnPair (T : C.IntegralLift) (hK : b.rep ∈ C.K)
    (hw : OnTorus i (moved χ w.rep)) (hξ : OnTorus i ξ) :
    T.Integrates w hw hξ μ₀ π (C.returnPair a b p hψ₂ hb hα ha hαT hψ₂T μ₀ A z ε) :=
  C.integrates_returnStandard a b p hψ₂ hb hα ha μ₀ _ ε _ T hK hw hξ
    (pairFamily_spec ψ C.K C.compact α hα ψ₂ hψ₂
      (common_modulus hψ₂ C hα hαT hψ₂T) A z)

end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
