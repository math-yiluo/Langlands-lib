import Langlands.Covering.CentralCoverStandardConstantTermOperator
import Langlands.Covering.CentralCoverUnipotentLift
import Langlands.Global.AdelicFoldConstantTermBridge

/-! # Comparison of folded and quotient constant terms on a covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm WeightedSiegel Langlands.Analysis.FibreAverage FoldConstantTermBridge

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G

section Average

variable {U : SubgroupFunctor G}

/-- Average over the normalized rational quotient of a closed adelic subgroup,
using the chosen lift to evaluate a covering function. -/
def coverQuotientConstantTerm (hClosed : IsClosed (adelicPoints F G U : Set A))
    (j : adelicPoints F G U →* E) (f : E → ℂ) (x : E) : ℂ :=
  ∫ q : AdelicSubgroupPoints.RationalQuotient F G U, f (j (Quotient.out q) * x)
    ∂(normalizedRationalQuotientHaarMeasure F G U (hclosed := hClosed))

theorem coverQuotientConstantTerm_eq_setIntegral (hClosed : IsClosed (adelicPoints F G U : Set A))
    (j : adelicPoints F G U →* E)
    (hj : Continuous j) {f : E → ℂ} (hf : Measurable f)
    (hInv : ∀ a : AdelicSubgroupPoints.rationalSubgroup F G U, ∀ x, f (j a.val * x) = f x)
    (x : E) :
    coverQuotientConstantTerm hClosed j f x =
      haveI : LocallyCompactSpace (adelicPoints F G U) :=
        hClosed.locallyCompactSpace
      let C := ConstantTermAverage.rationalFundamentalDomain F G U
      ((Measure.haar : Measure (adelicPoints F G U)) C).toReal⁻¹ •
        ∫ a in C, f (j a * x) ∂(Measure.haar : Measure (adelicPoints F G U)) := by
  let : IsClosed (adelicPoints F G U : Set A) := hClosed
  let : LocallyCompactSpace (adelicPoints F G U) := hClosed.locallyCompactSpace
  have hm : Measurable fun a : adelicPoints F G U => f (j a * x) :=
    hf.comp (hj.mul continuous_const).measurable
  unfold coverQuotientConstantTerm
  dsimp only
  rw [normalizedRationalQuotientHaarMeasure, integral_smul_measure,
    EisensteinConstantTerm.haar_fundamentalDomain_eq, quotientMassNormalizer, ENNReal.toReal_inv]
  congr 1
  exact RankinSelbergGlobal.Unfolding.integral_out_eq _ hm
    (fun a z => by
      change f (j (a.val * z) * x) = f (j z * x)
      rw [map_mul, mul_assoc, hInv a]) _ _

end Average

section Standard

variable [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "U[" J "]" => standardUnipotent i ν J
local notation "V[" J "]" => adelicPoints F G U[J]

include hπ hσ in
/-- The standard radical of a parabolic has a unique compatible lift. -/
theorem existsUnique_standardUnipotentLift (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (J : Set (characterLattice T)) (hJ : J ⊆ simpleRelativeRoots i ν) :
    ∃! j : V[J] →* E, IsUnipotentLift π σ V[J] j := by
  let jU := Standard.unipotentHom i ν J
  let : Smooth (Standard.unipotentScheme i ν J).X.hom := smooth_standardUnipotentScheme i ν hG hi hν J hJ
  rw [standardUnipotent_eq_range F G i ν J]
  exact coverUnipotentLift F G _ jU (Standard.isClosedSubgroup_unipotentHom i ν J)
    (RepresentationGrowth.isUnipotent_standardUnipotentScheme F G T i ν hG hi hν J hJ)
    inferInstance E π σ hπ hσ

/-- The folded standard average agrees with the normalized quotient constant
term on a measurable function invariant under the lifted rational minimal parabolic. -/
def CoverStandardConstantTermBridgeStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  IsFiniteCentralCovering π → IsConnectedReductive G → IsMaximalSplitTorus i → IsGenericCocharacter i ν →
  ∀ (J : Set (characterLattice T)), J ⊆ simpleRelativeRoots i ν →
    ∀ (j : V[J] →* E), IsUnipotentLift π σ V[J] j →
      ∀ (f : E → ℂ), Measurable f → IsLeftInvariantUnder Λ f →
        coverStandardFoldConstantTerm i ν hσ j f =
          coverQuotientConstantTerm (isClosed_adelicPoints_standardUnipotent F G i ν J) j f

theorem coverStandardConstantTermBridge : CoverStandardConstantTermBridgeStatement hσ i ν := by
  intro hπ hG hi hν J hJ j hj f hf hInv
  let := hπ.secondCountableTopology
  let : IsClosed (V[J] : Set A) := isClosed_adelicPoints_standardUnipotent F G i ν J
  let : LocallyCompactSpace V[J] := (inferInstance : IsClosed (V[J] : Set A)).locallyCompactSpace
  have hInvU (a : AdelicSubgroupPoints.rationalSubgroup F G U[J]) (x : E) :
      f (j a.val * x) = f x := by
    have hP : a.val.val ∈ ΓP := by
      rw [parabolicPrincipalSubgroup_eq_minimalParabolicImage F i ν]
      exact rationalSubgroup_standardUnipotent_le F G i ν (hG := hG) (hi := hi) (hν := hν)
        J hJ a.val a.property
    exact hInv (j a.val) ⟨⟨a.val.val, hP⟩,
      (hj.rational a.val (parabolicPrincipalSubgroup_le F p₀ hP)).symm⟩ x
  funext x
  rw [coverQuotientConstantTerm_eq_setIntegral _ j hj.continuous hf hInvU]
  exact foldConstantTerm_of_invariant _ _ _ _ _ _ (fun l y => hInv l.val l.property y) x

end Standard

end Langlands.Covering.CentralCover
