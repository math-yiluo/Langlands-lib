import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreCoset
import Langlands.Shimura.Unitary.PadicUnitaryChartCoset
import Langlands.Shimura.Unitary.SimilitudeUnitsEmbedding
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.Global.AdelicStandardLeviCompactAssembly

/-! # Good levels of the rational unitary group of a Harris division datum

The rational unitary group `G₀` of a central simple unitary datum is a closed subgroup of the
unit group `G_ℚ` of the algebra over `ℚ`. Pulling back the good levels of `G_ℚ` gives good
levels of `G₀`: the hyperspecial subgroup `unitaryLevel c` of the same chart `c` at good places
and the whole group elsewhere. They are open, compact at good places and uniformly integral, and
the points of `G₀(𝔸_ℚ)^T` lying in them outside `T` form an open subgroup, compact once `T`
contains the bad places. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Polynomial
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified KottwitzUnramified.PadicCharts CentralSimpleUnitaryData

section UnitaryLevels

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- **The inclusion of the unitary group in the unit group.** The rational unitary group `G₀`
included in the similitude group, followed by forgetting the multiplier. -/
def unitaryDivisionInclusion : G₀ ⟶ GQ :=
  D.rationalUnitaryInclusion ≫
    AlgebraInvolution.SchemeModel.toAlgebraUnits D.rationalBasis D.rationalInvolution

theorem isClosedSubgroup_unitaryDivisionInclusion :
    IsClosedSubgroup (unitaryDivisionInclusion D) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  exact IsClosedSubgroup.comp (i := D.rationalUnitaryInclusion)
    (AlgebraInvolution.SchemeModel.unitaryInclusion_isClosedImmersion D.rationalBasis
      D.rationalInvolution)
    (AlgebraInvolution.SchemeModel.toAlgebraUnits_isClosedImmersion D.rationalBasis
      D.rationalInvolution)

instance : IsClosedImmersion (unitaryDivisionInclusion D).hom.hom.left :=
  isClosedSubgroup_unitaryDivisionInclusion D

/-- The coordinates in `(S ⊗_ℚ A)ˣ` of the image in `G_ℚ` of a similitude are the unit of the
similitude. -/
private theorem affinePointsEquiv_toAlgebraUnits (S : CommAlgCat ℚ)
    (x : D.rationalGroupScheme.affinePoints S) :
    FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis S
        (D.rationalGroupScheme.affinePointsTarget
          (AlgebraInvolution.SchemeModel.toAlgebraUnits D.rationalBasis D.rationalInvolution)
          S x) =
      (D.rationalAffinePointsEquiv S x).val.1 := by
  change Corepresented.affinePointsEquiv (FiniteAlgebraUnits.functor ℚ A)
    (FiniteAlgebraUnits.corepresentableBy D.rationalBasis) S
    (x ≫ (AlgebraInvolution.SchemeModel.toAlgebraUnits D.rationalBasis
      D.rationalInvolution).hom.hom) = _
  rw [AlgebraInvolution.SchemeModel.toAlgebraUnits, Corepresented.groupSchemeMap_affinePoints]
  rfl

/-- The coordinates in `(S ⊗_ℚ A)ˣ` of the image in `G_ℚ` of a point of `G₀` are its unitary
coordinates. -/
theorem affinePointsEquiv_unitaryDivisionInclusion (S : CommAlgCat ℚ)
    (x : (G₀).affinePoints S) :
    FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis S
        ((G₀).affinePointsTarget (unitaryDivisionInclusion D) S x) =
      (D.rationalUnitaryAffinePointsEquiv S x : (S ⊗[ℚ] A)ˣ) := by
  have hx : (G₀).affinePointsTarget (unitaryDivisionInclusion D) S x =
      D.rationalGroupScheme.affinePointsTarget
        (AlgebraInvolution.SchemeModel.toAlgebraUnits D.rationalBasis D.rationalInvolution) S
        (x ≫ D.rationalUnitaryInclusion.hom.hom) := by
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc]
    rfl
  rw [hx, affinePointsEquiv_toAlgebraUnits,
    ← D.rationalUnitaryAffinePointsEquiv_inclusion S x]
  rfl

/-- At a finite place, the coordinates of the image in `G_ℚ(ℚ_q)` of a point of `G₀(ℚ_q)` are
the unit of its image in the similitude group. -/
theorem affinePointsEquiv_unitaryDivisionInclusion_inr (q : Global.FinitePlace ℚ)
    (x : PlaceGroupPoints ℚ G₀ (.inr q)) :
    FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q))
        ((G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr q)) x) =
      (D.unitaryLocalInclusion q x).val.1 :=
  affinePointsEquiv_unitaryDivisionInclusion D _ x

/-- **The good levels of `G₀`**: the preimages of the good levels of `G_ℚ` under the inclusion
`G₀(ℚ_v) → G_ℚ(ℚ_v)`. -/
def unitaryGoodLevels (v : Place ℚ) : Subgroup (PlaceGroupPoints ℚ G₀ v) :=
  (divisionGoodLevels D v).comap
    ((G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v))

theorem mem_unitaryGoodLevels {v : Place ℚ} (x : PlaceGroupPoints ℚ G₀ v) :
    x ∈ unitaryGoodLevels D v ↔
      (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) x ∈
        divisionGoodLevels D v :=
  Iff.rfl

/-- At a good place the good level of `G₀` is the hyperspecial subgroup `unitaryLevel` of the
chosen chart. -/
theorem unitaryGoodLevels_of_isDivisionGoodPlace {q : Global.FinitePlace ℚ}
    (hq : IsDivisionGoodPlace D q) :
    unitaryGoodLevels D (.inr q) = unitaryLevel (divisionGoodChart D hq) := by
  ext x
  rw [mem_unitaryGoodLevels, divisionGoodLevels_of_isDivisionGoodPlace D hq,
    mem_divisionRationalChartLevel_iff, affinePointsEquiv_unitaryDivisionInclusion_inr,
    mem_unitaryLevel]
  exact Iff.rfl

/-- The good levels of `G₀` are uniformly integral. -/
theorem isUniformlyIntegral_unitaryGoodLevels :
    IsUniformlyIntegral ℚ G₀ (unitaryGoodLevels D) :=
  IsUniformlyIntegral.comap_of_closedSubgroup (H := G₀) (isUniformlyIntegral_divisionGoodLevels D)
    (unitaryDivisionInclusion D) (isClosedSubgroup_unitaryDivisionInclusion D)

/-- Every good level of `G₀` is open. -/
theorem isOpen_unitaryGoodLevels (v : Place ℚ) :
    IsOpen (unitaryGoodLevels D v : Set (PlaceGroupPoints ℚ G₀ v)) :=
  (isOpen_divisionGoodLevels D v).preimage
    ((G₀).continuous_affinePointsTarget (placeCompletion ℚ v) (unitaryDivisionInclusion D))

/-- The good level of `G₀` at a good place is compact. -/
theorem isCompact_unitaryGoodLevels {q : Global.FinitePlace ℚ} (hq : IsDivisionGoodPlace D q) :
    IsCompact (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q))) :=
  ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inr q))
    (unitaryDivisionInclusion D)).isCompact_preimage (isCompact_divisionGoodLevels D hq)

/-- **Openness away from any set of places.** The adelic points of `G₀` whose components outside
`T` lie in the good levels form an open set. -/
theorem isOpen_forall_atPlace_mem_unitaryGoodLevels (T : Set (Place ℚ)) :
    IsOpen {x : AdelicGroupPoints ℚ G₀ |
      ∀ i, i ∉ T → atPlace ℚ G₀ i x ∈ unitaryGoodLevels D i} := by
  have h := (isOpen_forall_atPlace_mem_divisionGoodLevels D T).preimage
    (map ℚ G₀ GQ (unitaryDivisionInclusion D)).continuous
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_unitaryGoodLevels]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  change _ ↔ atPlace ℚ GQ i (map ℚ G₀ GQ (unitaryDivisionInclusion D) x) ∈ _
  rw [atPlace_map]

/-- The good units of `G₀(𝔸_ℚ)^T`: the points trivial at `T` whose components outside `T` lie in
the good levels, as an open subgroup. -/
def unitaryAwayUnits (T : Finset (Place ℚ)) : OpenSubgroup (awayKernel ℚ G₀ T) :=
  awayUnitOpenSubgroup (unitaryGoodLevels D)
    (isOpen_forall_atPlace_mem_unitaryGoodLevels D (T : Set (Place ℚ)))

theorem mem_unitaryAwayUnits {T : Finset (Place ℚ)} (x : awayKernel ℚ G₀ T) :
    x ∈ unitaryAwayUnits D T ↔
      ∀ i ∉ T, atPlace ℚ G₀ i (x : AdelicGroupPoints ℚ G₀) ∈ unitaryGoodLevels D i :=
  Iff.rfl

theorem coe_unitaryAwayUnits (T : Finset (Place ℚ)) :
    ((unitaryAwayUnits D T : Subgroup (awayKernel ℚ G₀ T))) =
      awayUnitSubgroup (unitaryGoodLevels D) :=
  rfl

/-- The good units of `G₀(𝔸_ℚ)^T` are compact once `T` contains the bad places. -/
theorem isCompact_unitaryAwayUnits {T : Finset (Place ℚ)} (hT : divisionBadPlaces D ⊆ T) :
    IsCompact (unitaryAwayUnits D T : Set (awayKernel ℚ G₀ T)) := by
  refine isCompact_awayUnitSubgroup (unitaryGoodLevels D)
    (isUniformlyIntegral_unitaryGoodLevels D) fun i hi => ?_
  obtain ⟨q, rfl, hq⟩ := exists_isDivisionGoodPlace_of_not_mem D fun h => hi (hT h)
  exact isCompact_unitaryGoodLevels D hq

/-- **Adelic points of `G₀` lie in the good levels at almost all places.** -/
theorem eventually_atPlace_mem_unitaryGoodLevels (y : AdelicGroupPoints ℚ G₀) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite,
      atPlace ℚ G₀ (.inr q) y ∈ unitaryGoodLevels D (.inr q) := by
  filter_upwards [eventually_atPlace_mem_divisionGoodLevels D
    (map ℚ G₀ GQ (unitaryDivisionInclusion D) y)] with q hq
  rw [mem_unitaryGoodLevels, ← atPlace_map]
  exact hq

end UnitaryLevels

end Langlands.Shimura.HarrisClozel
