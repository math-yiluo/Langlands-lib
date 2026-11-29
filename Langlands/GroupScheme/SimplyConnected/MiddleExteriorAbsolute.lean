import Langlands.GroupScheme.SimplyConnected.MiddleExteriorIntertwiner
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.LocalGroupIsoRefinement
import Langlands.GroupScheme.Reductive.TitsMaximalWeight
import Langlands.Algebra.BrauerComparison.TwistedFixedChart
import Langlands.GroupScheme.Chevalley.MiddleExteriorDescent

/-! # The middle exterior Tits class over an enlarged splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SpecialLinearTitsCocycle

open MatrixRepresentation Chevalley
open Langlands.BrauerComparison
open Langlands.Algebra.GaloisTwistedMatrix
open Langlands.CentralSimple.SemilinearGaloisAction
open Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle

variable {K L M : Type u} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K L]
  {G : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
  (E : LocalGroupIso (SpecialLinear.groupScheme (Fin (n + 1)) (CommRingCat.of K)) G
    (cover K L))

omit [Normal K L] in
private theorem coefficients_coverMap {Z : Over (Spec (CommRingCat.of K))}
    (a : Z ⟶ cover K M) :
    coefficients (a ≫ GaloisCocycle.coverMap K L M) =
      (coefficients a).comp (algebraMap L M) := by
  change (((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap L M))).appTop ≫ a.left.appTop).hom) = _
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

private theorem discrepancy_refine_coverMap (σ : Gal(M/K))
    {Z : Over (Spec (CommRingCat.of K))} (a : Z ⟶ cover K M)
    (g : SpecialLinearGroup (Fin (n + 1)) Γ(Z.left, ⊤)) :
    discrepancy (E.refine (GaloisCocycle.coverMap K L M)) σ a g =
      discrepancy E (σ.restrictNormal L) (a ≫ GaloisCocycle.coverMap K L M) g := by
  let r : cover K M ⟶ cover K L := GaloisCocycle.coverMap K L M
  let s := coverAut K M σ
  let t := coverAut K L (σ.restrictNormal L)
  have hst : s ≫ r = r ≫ t := GaloisCocycle.arrow_coverMap K L M σ
  have h : (a ≫ s) ≫ r = (a ≫ r) ≫ t :=
    (Category.assoc a s r).trans
      ((congrArg (fun b : cover K M ⟶ cover K L => a ≫ b) hst).trans
        (Category.assoc a r t).symm)
  exact congrArg (fun b : Z ⟶ cover K L =>
    SpecialLinear.pointsEquiv (Fin (n + 1)) (CommRingCat.of K) Z
      ((E.toFun (a ≫ r)).symm
        (E.toFun b ((SpecialLinear.pointsEquiv (Fin (n + 1)) (CommRingCat.of K) Z).symm g))))
    h

private theorem hasInnerDiscrepancy_refine_coverMap (σ : Gal(M/K))
    (X : GL (Fin (n + 1)) L) (h : HasInnerDiscrepancy E (σ.restrictNormal L) X) :
    HasInnerDiscrepancy (E.refine (GaloisCocycle.coverMap K L M)) σ
      (GeneralLinearGroup.map (algebraMap L M) X) := by
  intro Z a g
  rw [discrepancy_refine_coverMap, h, coefficients_coverMap]
  rfl

private theorem hasOuterDiscrepancy_refine_coverMap (σ : Gal(M/K))
    (X : GL (Fin (n + 1)) L) (h : HasOuterDiscrepancy E (σ.restrictNormal L) X) :
    HasOuterDiscrepancy (E.refine (GaloisCocycle.coverMap K L M)) σ
      (GeneralLinearGroup.map (algebraMap L M) X) := by
  intro Z a g
  rw [discrepancy_refine_coverMap, h, coefficients_coverMap]
  rfl

section Middle

variable {m : ℕ}
  (E : LocalGroupIso (SpecialLinear.groupScheme (Fin (2 * (m + 1))) (CommRingCat.of K)) G
    (cover K L))
  (H : Subgroup (Gal(L/K))) (P : Gal(L/K) → GL (Fin (2 * (m + 1))) L)

local notation "I" => MiddleExteriorIndices (m + 1)
local notation "r" => GaloisCocycle.coverMap K L M
local notation "Hₘ" => H.comap (AlgEquiv.restrictNormalHom (K₁ := M) L)
local notation "Pₘ" => fun σ : Gal(M/K) =>
  GeneralLinearGroup.map (algebraMap L M) (P (AlgEquiv.restrictNormal σ L))

private theorem middleExteriorLift_refine_coverMap (σ : Gal(M/K)) :
    middleExteriorLift (m + 1) Hₘ Pₘ σ =
      GeneralLinearGroup.map (algebraMap L M)
        (middleExteriorLift (m + 1) H P (σ.restrictNormal L)) := by
  by_cases hσ : σ.restrictNormal L ∈ H
  · have h : σ ∈ Hₘ := hσ
    rw [middleExteriorLift, ite_eq_left h, middleExteriorLift, ite_eq_left hσ,
      exteriorGL_naturality]
  · have h : σ ∉ Hₘ := hσ
    rw [middleExteriorLift, ite_eq_right h, middleExteriorLift, ite_eq_right hσ,
      map_mul, middleExteriorGramUnit_map, exteriorGL_naturality]

variable [IsAffineHom G.X.hom]

local instance upperAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K M)).obj G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap K M)))

/-- The exterior representation after refining a chart retains the inverse
intertwiners of the restricted automorphisms, with coefficients extended. -/
theorem middleExterior_intertwines_refine_coverMap
    (hI : ∀ σ ∈ H, HasInnerDiscrepancy E σ (P σ))
    (hO : ∀ σ ∉ H, HasOuterDiscrepancy E σ (P σ)) (σ : Gal(M/K)) :
    (exteriorOnChart (E.refine r) (m + 1)).Intertwines
      (galoisTwist σ (exteriorOnChart (E.refine r) (m + 1)))
      (extendedInverseLift M (middleExteriorLift (m + 1) H P) σ : Matrix I I M) := by
  have h := middleExterior_intertwines (E.refine r) Hₘ Pₘ
    (fun s hs => hasInnerDiscrepancy_refine_coverMap E s _ (hI _ hs))
    (fun s hs => hasOuterDiscrepancy_refine_coverMap E s _ (hO _ hs)) σ
  rw [middleExteriorLift_refine_coverMap H P σ, ← map_inv] at h
  exact h

end Middle

omit [Normal K L] in
/-- The middle exterior representation in a split special-linear chart
refined along an extension of the coefficient field. -/
def middleExteriorOnRefinedChart {m : ℕ}
    (E : LocalGroupIso (SpecialLinear.groupScheme (Fin (2 * (m + 1))) (CommRingCat.of K)) G
      (cover K L)) :
    MatrixRepresentation ((GroupScheme.baseChange (algebraBaseMap K M)).obj G)
      (MiddleExteriorIndices (m + 1)) :=
  exteriorOnChart (E.refine (GaloisCocycle.coverMap K L M)) (m + 1)

section Class

variable {m : ℕ}
  (E : LocalGroupIso (SpecialLinear.groupScheme (Fin (2 * (m + 1))) (CommRingCat.of K)) G
    (cover K L))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [FiniteDimensional K L] [IsGalois K L]
  [IsGalois K M] [IsSepClosure K M]
  {F : IntermediateField K L} [Normal K F] [Algebra.IsQuadraticExtension K F]
  (c : Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle F (Fin (2 * (m + 1))))
  (q : GaloisPinningData K M G)

local notation "ρ" => middleExteriorOnRefinedChart (M := M) E
local notation "I" => MiddleExteriorIndices (m + 1)

/-- A star-fixed maximal weight of multiplicity one in the middle exterior
representation has Tits obstruction equal to the discriminant class of the
unitary algebra in the supplied chart. -/
theorem titsObstructionValue_middleExterior
    (hI : ∀ σ ∈ F.fixingSubgroup, HasInnerDiscrepancy E σ (c.x σ))
    (hO : ∀ σ ∉ F.fixingSubgroup, HasOuterDiscrepancy E σ (c.x σ))
    (hspan : q.toSplitPinning.rootDatum.corootSpan ℤ = ⊤)
    {nu : characterLattice q.toSplitPinning.torus} (hfix : q.IsStarFixedWeight nu)
    (hmult : Module.finrank M (q.toSplitPinning.representationWeightSpace ρ nu) = 1)
    (hmaximal : ∀ mu, q.toSplitPinning.representationWeightSpace ρ mu ≠ ⊥ →
      mu - nu ∈ q.toSplitPinning.positiveRootMonoid → mu = nu) :
    q.titsObstructionValue hspan nu hfix = c.chartDiscriminantClass := by
  let : Nonempty I := middleExteriorIndices_nonempty (m + 1)
  let P := middleExteriorLift (m + 1) F.fixingSubgroup c.x
  let T (σ : Gal(M/K)) : Matrix I I M := extendedInverseLift M P σ
  have hT (σ : Gal(M/K)) : Intertwines ρ (galoisTwist σ ρ) (T σ) :=
    middleExterior_intertwines_refine_coverMap E F.fixingSubgroup c.x hI hO σ
  have hu (σ : Gal(M/K)) : IsUnit (T σ) := (extendedInverseLift M P σ).isUnit
  have hact (s : Gal(L/K)) (X : Matrix I I L) :
      (Langlands.CentralSimple.splittingChartIndexAction c.middleExteriorSplittingChart).act s X =
        (P s : Matrix I I L) * X.map s * (↑((P s)⁻¹) : Matrix I I L) :=
    (matrixFixedSplittingChart_action c.middleExteriorAction s X).trans
      (c.middleExteriorAction_act s X)
  have hB : Submodule.span M (twistedFixed T : Set (Matrix I I M)) = ⊤ := by
    rw [← range_enlargedSplittingChart_eq_twistedFixed M hact]
    exact span_splittingChartEmbedding _
  rw [q.titsObstructionValue_of_maximal hspan T hT hu (twistedFixed T) le_rfl hB
    (titsAlgebra_le_twistedFixed T hT) hfix hmult hmaximal, ← c.middleExteriorCSA_classOf M]
  apply Brauer.classOf_eq_of_algEquiv
  exact (twistedFixedEnlargedChartEquiv M hact).symm

end Class

end Langlands.GroupScheme.SpecialLinearTitsCocycle
