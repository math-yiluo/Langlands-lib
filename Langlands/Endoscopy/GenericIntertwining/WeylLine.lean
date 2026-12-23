import Langlands.Endoscopy.GenericIntertwining.FlatContinuation
import Langlands.Endoscopy.GenericIntertwining.FlatReturn
import Langlands.Endoscopy.GenericIntertwining.Jacquet

/-! # Meromorphic tests in the original Weyl models -/

open Filter
open scoped ValuativeRel
set_option maxHeartbeats 650000
noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.ActualCommonLeviV3
open Aubert.General Induction DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor UnramifiedOperatorFamily
open CompactInduction

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open StandardIntertwining DynamicCommonLeviPresentationComparison DynamicCommonLeviStructuralComparison
open DynamicCommonLeviPresentationReduction DynamicCommonLeviPresentations
open Langlands.GroupScheme.MatrixRepresentation

attribute [local instance]
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    {χ ψ ξ α : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S}

open ClassicalTable SignedPermutation HarmonicAnalysis

namespace CompactModel

local notation "Γ" => RationalPoint F G.X

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem parabolic_at {g : Γ} (h : moved χ g = α) (x : Γ) :
    x ∈ parabolic χ ↔ g * x * g⁻¹ ∈ parabolic α := by
  subst α
  simpa only [constantPoint_self] using Dynamic.mem_parabolic_conj χ g (x := x)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem radical_at {g : Γ} (h : moved χ g = α) (x : Γ) :
    x ∈ radical χ ↔ g * x * g⁻¹ ∈ radical α := by
  subst α
  simpa only [constantPoint_self] using Dynamic.mem_unipotent_conj χ g (x := x)

variable {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    {P : Positions i s t e χ ψ ξ a.rep b.rep} {A : SmoothRep.{0,u,uV} ℂ (levi ψ)}
    (Y : TorusLine (DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ))

omit [LocallyOfFiniteType G.X.hom] in
private theorem move_cancel (b : Lift (datum ψ) (datum ξ)) : moved (moved ξ b.rep⁻¹) b.rep = ξ := by
  rw [← moved_mul, mul_inv_cancel]
  simp only [moved, innerIso_one_hom, Category.comp_id]

/-- The actual middle inducing representation at a point of the line. -/
abbrev lineTwist (A : SmoothRep.{0,u,uV} ℂ (levi ψ)) (z : ℂ) :=
  A.twist (parameterTransport ψ (Y.point z)).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker (leviNormCharacters ψ) (parameterTransport ψ (Y.point z)))

include C in
private theorem compact_trivial (z : ℂ) (m : levi ψ) (hm : (m : Γ) ∈ C.K) :
    (parameterTransport ψ (Y.point z)).val.toMonoidHom m = 1 :=
  unramified_eq_one_of_mem_compact (commonDecomposition ψ ψ rfl) C.K
    (DynamicOppositeCanonicalScalar.parabolic_isClosed ψ) C.compact (leviNormCharacters ψ)
    (fun x => (DynamicOppositeCanonicalScalar.normCharacters_continuous ψ x).comp
      (parameterHomeomorph ψ).symm.continuous) (commonProjection_continuous ψ ψ rfl)
    (parameterTransport ψ (Y.point z)) m hm

namespace ContinuedStep

variable (Z : C.ContinuedStep a b P A)
    {V : Type uW} [AddCommGroup V] [Module ℂ V] {π : ℂ → Representation ℂ (datum χ).M V}
    (ε : ∀ z, (a.act (π z)).Equiv (lineTwist Y A z).representation)
    (he : ∀ z, (ε z).toLinearEquiv = (ε 0).toLinearEquiv)

/-- Translate and identify a source section before applying the common-Levi operator. -/
def sourceMap (C : CompactModel i) (P : Positions i s t e χ ψ ξ a.rep b.rep) (z : ℂ) :
    (datum χ).sections (π z) →ₗ[ℂ] lineSection Y (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) A z :=
  (a.standardSource (π := π z) (A := lineTwist Y A z)
    (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩)) (radical_isClosed _)
    (parabolic_at rfl) (radical_at rfl)
    (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive) (ε z)).toLinearMap

include he in
theorem sourceMap_flat (C : CompactModel i) (P : Positions i s t e χ ψ ξ a.rep b.rep)
    (ha : a.rep ∈ C.K) (f : ∀ z, (datum χ).sections (π z)) (hf : Flat (datum χ) C.K.toSubgroup π f)
    (z : ℂ) : C.lineRestriction Y (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) A z (sourceMap Y ε C P z (f z)) =
      C.lineRestriction Y (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) A 0 (sourceMap Y ε C P 0 (f 0)) := by
  refine (lineRestriction_eq_iff (C := C) (h₀ := (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩)) (A := A) Y z 0
    (sourceMap Y ε C P z (f z)) (sourceMap Y ε C P 0 (f 0))).mpr ?_
  intro k
  exact LiftProduct.standardSource_eq_on (a := a) (A := A) (π := π z) (π' := π 0)
    (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩)) (radical_isClosed _)
    (parabolic_at rfl) (radical_at rfl)
    (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive)
    (ε z) (ε 0) (he z) (K := C.K.toSubgroup) ha (f z) (f 0) (hf z) k.val k.property

variable [MeasurableSpace F] (μ₀ : AdditiveHaarMeasure F)

/-- Return to the final target, including the scale for the original lift. -/
def targetMap (C : CompactModel i) (P : Positions i s t e χ ψ ξ a.rep b.rep) (z : ℂ) :
    lineSection Y (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) A z →ₗ[ℂ] (datum ξ).sections (w.act (π z)) :=
  (p.returnTarget (π := π z) (A := lineTwist Y A z)
    (commonDecomposition ψ (moved ξ b.rep⁻¹) (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)) (radical_isClosed _)
    (parabolic_at (move_cancel b)) (radical_at (move_cancel b))
    (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive) (ε z)
    (μ₀.measure (𝒪[F] : Set F) ^ inversionDimension w).toNNReal).toLinearMap

include he in
theorem targetMap_flat (C : CompactModel i) (P : Positions i s t e χ ψ ξ a.rep b.rep)
    (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)
    (v : CompactInductionPicture (commonDecomposition ψ (moved ξ b.rep⁻¹) (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)) C.K A) :
    Flat (datum ξ) C.K.toSubgroup (fun z => w.act (π z))
      (fun z => targetMap p Y ε μ₀ C P z ((C.lineRestriction Y (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) A z).symm v)) := by
  intro z k hk
  refine p.returnTarget_eq_on (A := A) (π := π z) (π' := π 0)
    (commonDecomposition ψ (moved ξ b.rep⁻¹) (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)) (radical_isClosed _)
    (parabolic_at (move_cancel b)) (radical_at (move_cancel b))
    (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive)
    (μ₀.measure (𝒪[F] : Set F) ^ inversionDimension w).toNNReal
    (ε z) (ε 0) (he z) (K := C.K.toSubgroup) ha hb hw ?_
    ((C.lineRestriction Y (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) A z).symm v) ((C.lineRestriction Y (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) A 0).symm v) ?_ k hk
  · exact fun m hm => (compact_trivial (C := C) Y z m hm).trans (compact_trivial (C := C) Y 0 m hm).symm
  · intro x hx
    exact (lineExtension_eval Y z v ⟨x, hx⟩).trans (lineExtension_eval Y 0 v ⟨x, hx⟩).symm

/-- The simultaneous regular value in the original models factors through
our two maps and the outer common-Levi continuation. -/
theorem total_apply {z : ℂ} (hz : Y.point z ∈ Z.regular) (f : (datum χ).sections (π z)) :
    Z.total p μ₀ ⟨Y.point z, hz⟩ (ε z) f = targetMap p Y ε μ₀ C P z
      (Z.outer.operator Z.isOpen Z.hasPoint ⟨Y.point z, hz.2⟩ (sourceMap Y ε C P z f)) :=
  p.returnStandard_apply (π := π z) (A := lineTwist Y A z)
    (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩))
    (radical_isClosed (moved χ a.rep))
    (commonDecomposition ψ (moved ξ b.rep⁻¹) (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩))
    (radical_isClosed (moved ξ b.rep⁻¹))
    (parabolic_at rfl) (radical_at rfl)
    (parabolic_at (move_cancel b)) (radical_at (move_cancel b))
    (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive)
    (DynamicOppositeCanonicalScalar.radical_unimodular _ C.level.reductive) (ε z)
    (μ₀.measure (𝒪[F] : Set F) ^ inversionDimension w).toNNReal
    (Z.outer.operator Z.isOpen Z.hasPoint ⟨Y.point z, hz.2⟩) f

include he in
/-- Meromorphicity of a continued Weyl operator tested by a family of
functionals that is meromorphic on flat target sections. -/
theorem total_meromorphic {U : Set ℂ} {z₀ : ℂ} (hz₀ : Y.point z₀ ∈ Z.regular)
    (ha : a.rep ∈ C.K) (hb : b.rep ∈ C.K) (hw : w.rep ∈ C.K)
    (Λ : ∀ z, Module.Dual ℂ ((datum ξ).sections (w.act (π z))))
    (hΛ : ∀ g : ∀ z, (datum ξ).sections (w.act (π z)),
      Flat (datum ξ) C.K.toSubgroup (fun z => w.act (π z)) g → MeromorphicOn (fun z => Λ z (g z)) U)
    (J : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z))))
    (hJ : ∀ z (hz : Y.point z ∈ Z.regular), J z = Z.total p μ₀ ⟨Y.point z, hz⟩ (ε z))
    (f : ∀ z, (datum χ).sections (π z)) (hf : Flat (datum χ) C.K.toSubgroup π f) :
    MeromorphicOn (fun z => Λ z (J z (f z))) U := by
  refine Z.outer.operator_meromorphic Y Z.isOpen Z.hasPoint (t := z₀) hz₀.2
    (fun z => sourceMap Y ε C P z (f z)) (sourceMap_flat Y ε he C P ha f hf)
    (fun z => (Λ z).comp (targetMap p Y ε μ₀ C P z)) ?_ _ ?_
  · intro v
    exact hΛ _ (targetMap_flat p Y ε he μ₀ C P ha hb hw v)
  · intro q _
    filter_upwards [Z.eventually_regular Y hz₀ q] with z hz
    intro _
    rw [hJ z hz]
    exact congrArg (Λ z) (Z.total_apply p Y ε μ₀ hz (f z))

end ContinuedStep
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
