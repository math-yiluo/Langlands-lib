import Langlands.Endoscopy.GenericIntertwining.StandardContinuation
import Langlands.Endoscopy.GenericIntertwining.StandardComposition
import Langlands.Representation.Plancherel.DynamicContinuedPairComposition

/-! # Regular values for a maximal step in the original Weyl models -/

set_option maxHeartbeats 400000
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
    {χ ψ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {s t e : cocharacterLattice S}

open ClassicalTable SignedPermutation HarmonicAnalysis

namespace CompactModel

/-- A simultaneous continuation at the middle Levi, with the two
translated outer parabolics determined by the chosen lifts. -/
structure ContinuedStep (C : CompactModel i)
    (a : Lift (datum χ) (datum ψ)) (b : Lift (datum ψ) (datum ξ))
    (P : Positions i s t e χ ψ ξ a.rep b.rep) (A : SmoothRep.{0,u,uV} ℂ (levi ψ)) where
  initial : Set (unramifiedCharacters (normCharacters ψ))
  isOpen : IsOpen initial
  hasPoint : initial.Nonempty
  left : C.PairOn (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) rfl A initial
  right : C.PairOn rfl (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) A initial
  outer : C.PairOn (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩)
    (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) A initial

namespace ContinuedStep

variable {m : ℕ} {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {P : Positions i s t e χ ψ ξ a.rep b.rep} {A : SmoothRep.{0,u,uV} ℂ (levi ψ)}

/-- For an admissible representation of finite length the three
presentations can always start on the same nonempty open set. -/
theorem nonempty (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (hadm : A.IsAdmissible) (hfin : A.HasFiniteLength) : Nonempty (C.ContinuedStep a b P A) := by
  obtain ⟨D, ho, hn, hD⟩ := C.exists_open_tripleDomain a b P A H move hadm hfin
  have ht₀ : OnTorus i (moved χ a.rep) := ⟨s, P.source⟩
  have ht₁ : OnTorus i ψ := ⟨t, P.middle⟩
  have ht₂ : OnTorus i (moved ξ b.rep⁻¹) := ⟨e, P.target⟩
  have h₀ := centralizer_eq C.level a ht₀ ht₁
  have h₂ := centralizer_eq C.level (reverse b) ht₂ ht₁
  obtain ⟨l⟩ := PairOn.nonempty (C := C) (h₀ := h₀) (h₁ := rfl) ho hn ht₀ ht₁ hadm hfin
    (fun _ hz => (hD hz).1)
  obtain ⟨q⟩ := PairOn.nonempty (C := C) (h₀ := rfl) (h₁ := h₂) ho hn ht₁ ht₂ hadm hfin
    (fun _ hz => (hD hz).2.1)
  obtain ⟨o⟩ := PairOn.nonempty (C := C) (h₀ := h₀) (h₁ := h₂) ho hn ht₀ ht₂ hadm hfin
    (fun _ hz => (hD hz).2.2)
  exact ⟨D, ho, hn, l, q, o⟩

variable (X : C.ContinuedStep a b P A)

def regular : Set (unramifiedCharacters (normCharacters ψ)) :=
  X.left.presentation.regularRegion ∩ X.right.presentation.regularRegion ∩
    X.outer.presentation.regularRegion

theorem initial_regular : X.initial ⊆ X.regular := fun _ hz =>
  ⟨⟨X.left.presentation.subset_regularRegion hz, X.right.presentation.subset_regularRegion hz⟩,
    X.outer.presentation.subset_regularRegion hz⟩

theorem initial_converges : X.initial ⊆ C.tripleDomain a b P A := fun _ hz =>
  ⟨X.left.converges hz, X.right.converges hz, X.outer.converges hz⟩

theorem regular_open : IsOpen X.regular :=
  (X.left.presentation.regularRegion_isOpen.inter X.right.presentation.regularRegion_isOpen).inter
    X.outer.presentation.regularRegion_isOpen

theorem regular_dense : Dense X.regular := by
  have hp := DynamicOppositeCanonicalScalar.parameterProjection_continuous ψ
  have hH := parameterScheme_isConnectedReductive ψ C.level.reductive
  have hl := continuation_regularRegion_dense (parameterScheme ψ) hp hH X.left.presentation X.hasPoint
  have hr := continuation_regularRegion_dense (parameterScheme ψ) hp hH X.right.presentation X.hasPoint
  have ho := continuation_regularRegion_dense (parameterScheme ψ) hp hH X.outer.presentation X.hasPoint
  exact (hl.inter_of_isOpen_right hr X.right.presentation.regularRegion_isOpen).inter_of_isOpen_right
    ho X.outer.presentation.regularRegion_isOpen

variable {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    [MeasurableSpace F] (μ₀ : AdditiveHaarMeasure F)
    (z : X.regular) {V : Type uW} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (datum χ).M V}
    (ε : (a.act π).Equiv (A.twist (parameterTransport ψ z.val).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters ψ) (parameterTransport ψ z.val))).representation)

/-- The first continued operator in the original Weyl models. -/
def first : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π)) :=
  C.weylStandard a ⟨s, P.source⟩ ⟨t, P.middle⟩ _ ε μ₀
    (X.left.operator X.isOpen X.hasPoint ⟨z.val, z.property.1.1⟩)

/-- The second continued operator takes the first target as its source. -/
def second : ((datum ψ).ind (a.act π)).IntertwiningMap ((datum ξ).ind (b.act (a.act π))) :=
  C.secondStandard b (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) μ₀ _ ε
    (X.right.operator X.isOpen X.hasPoint ⟨z.val, z.property.1.2⟩)

/-- The single continued operator for the original composite representative. -/
def total : ((datum χ).ind π).IntertwiningMap ((datum ξ).ind (w.act π)) :=
  C.returnStandard a b p (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) rfl
    (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) μ₀ _ ε
    (X.outer.operator X.isOpen X.hasPoint ⟨z.val, z.property.2⟩) rfl

/-- Continued product formula, including the representative correction. -/
theorem total_eq_comp (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r) :
    X.total p μ₀ z ε = ((datum ξ).map (p.align π)).comp
      ((X.second μ₀ z ε).comp (X.first μ₀ z ε)) := by
  have hd : IsDistanceAdditive (moved χ a.rep) ψ (moved ξ b.rep⁻¹) := by
    rw [P.source, P.target, P.middle]
    exact H.distance C.level move
  have he := X.left.operator_comp X.isOpen X.hasPoint X.right X.outer
    ⟨s, P.source⟩ ⟨t, P.middle⟩ ⟨e, P.target⟩ hd z
  exact C.returnStandard_comp b (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)
    μ₀ _ (X.right.operator X.isOpen X.hasPoint ⟨z.val, z.property.1.2⟩) a p
    ⟨s, P.source⟩ ⟨t, P.middle⟩ ε (X.left.operator X.isOpen X.hasPoint ⟨z.val, z.property.1.1⟩)
    (X.outer.operator X.isOpen X.hasPoint ⟨z.val, z.property.2⟩)
    (P.dimension H C.level.torus.isSplitSubtorus.1 p move) he

/-- On the initial open set, the first factor is the original translated
standard integral, with its original Haar normalization. -/
theorem first_agrees (hz : z.val ∈ X.initial) :
    X.first μ₀ z ε = C.weylPair a ⟨s, P.source⟩ ⟨t, P.middle⟩ μ₀ A
      ⟨z.val, X.left.converges hz⟩ ε := by
  unfold first
  rw [X.left.operator_agrees X.isOpen X.hasPoint ⟨z.val, hz⟩]
  rfl

omit [LocallyOfFiniteType G.X.hom] [MeasurableSpace F] in
private theorem trivial_moved : moved ψ (Lift.unitShift (datum ψ)).conjugator.rep = ψ := by
  change moved ψ 1 = ψ
  simp only [moved, innerIso_one_hom, Category.comp_id]

theorem second_agrees (hz : z.val ∈ X.initial) :
    X.second μ₀ z ε =
      C.returnPair (Lift.unitShift (datum ψ)).conjugator.toLift b b.unitProduct
        (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) rfl rfl trivial_moved
        ⟨t, P.middle⟩ ⟨e, P.target⟩ μ₀ A ⟨z.val, X.right.converges hz⟩
        (((Lift.unitShift (datum ψ)).identify (a.act π)).trans ε) := by
  unfold second
  rw [X.right.operator_agrees X.isOpen X.hasPoint ⟨z.val, hz⟩]
  rfl

theorem total_agrees (hz : z.val ∈ X.initial) :
    X.total p μ₀ z ε =
      C.returnPair a b p (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)
        rfl (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) rfl
        ⟨s, P.source⟩ ⟨e, P.target⟩ μ₀ A ⟨z.val, X.outer.converges hz⟩ ε := by
  unfold total
  rw [X.outer.operator_agrees X.isOpen X.hasPoint ⟨z.val, hz⟩]
  rfl

end ContinuedStep
end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
