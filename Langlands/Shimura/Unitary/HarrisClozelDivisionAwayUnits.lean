import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalGoodPlaces
import Langlands.Shimura.Unitary.HarrisClozelRationalFibreClasses
import Langlands.TraceFormula.AdelicOrbitalSplit
import Langlands.Global.AdelicGroupCoordinateOpen

/-! # The Harris division group over `ℚ` away from a finite set of places

For the Harris division group `G_ℚ` over `ℚ` and a finite set `T` of places of `ℚ`, the points
of `G_ℚ(𝔸_ℚ)^T` (trivial at `T`) whose components outside `T` lie in the good levels
`divisionGoodLevels D` form an open subgroup `divisionAwayUnits D T`. It is compact once `T`
contains the infinite place and the finitely many finite places that are not good
(`isCompact_divisionAwayUnits`), and the twist preserves it.

The component at every place of the image in `G_ℚ(𝔸_ℚ)` of a rational point of the division
group with unit `a` is the point with coordinates `1 ⊗ a`
(`atPlace_divisionRationalAdelicEquiv_rational`). For `a` with regular twisted norm, outside a
finite set of places the coset conditions of the good levels glue to the twisted coset condition
in `G_ℚ(𝔸_ℚ)^T` (`exists_finset_isTwistedCosetCondition_divisionAwayUnits`). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified KottwitzUnramified.PadicCharts

section Coordinates

variable {k A : Type} [Field k] [Ring A] [Algebra k A] {m : ℕ} (b : Module.Basis (Fin m) k A)
  {J : Type} (b' : Module.Basis J k A)

/-- The coordinates in a basis `b'` of a point of the unit group scheme of `A` and of its
inverse are values of regular functions: for `j = (e, i)`, the `i`-th `b'`-coordinate of the
point (`e = true`) or of its inverse (`e = false`). -/
theorem exists_unitCoordinate_regularFunctions :
    ∃ a : Bool × J → Γ((FiniteAlgebraUnits.groupScheme b).X.left, ⊤),
      ∀ (j : Bool × J) (R : CommAlgCat.{0} (CommRingCat.of k))
        (p : (FiniteAlgebraUnits.groupScheme b).affinePoints R),
        (FiniteAlgebraUnits.groupScheme b).affinePointEvaluation R p (a j) =
          (b'.baseChange R).repr
            ((if j.1 then FiniteAlgebraUnits.affinePointsEquiv b R p
              else (FiniteAlgebraUnits.affinePointsEquiv b R p)⁻¹ : (R ⊗[k] A)ˣ) : R ⊗[k] A) j.2 := by
  choose a ha using fun j : Bool × J => exists_regularFunction_of_natural
    (FiniteAlgebraUnits.groupScheme b)
    (fun R p => (b'.baseChange R).repr
      ((if j.1 then FiniteAlgebraUnits.affinePointsEquiv b R p
        else (FiniteAlgebraUnits.affinePointsEquiv b R p)⁻¹ : (R ⊗[k] A)ˣ) : R ⊗[k] A) j.2)
    (by
      intro R S f p
      rw [GroupScheme.affinePointMap_apply, FiniteAlgebraUnits.affinePointsEquiv_naturality]
      rcases j with ⟨_ | _, i⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, ← map_inv, Units.coe_map]
        exact ReducedNorm.coordinates_naturality b' f.hom _ i
      · simp only [↓reduceIte, Units.coe_map]
        exact ReducedNorm.coordinates_naturality b' f.hom _ i)
  exact ⟨a, ha⟩

end Coordinates

section AwayUnits

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D

/-- The rational twist acts place by place (argument order of `awayKernelTwist`). -/
theorem divisionRationalAdelicTwist_atPlace (y : AdelicGroupPoints ℚ GQ) (v : Place ℚ) :
    atPlace ℚ GQ v (divisionRationalAdelicTwist D y) =
      divisionRationalLocalTwist D v (atPlace ℚ GQ v y) :=
  atPlace_divisionRationalAdelicTwist D v y

/-- Every good level is open. -/
theorem isOpen_divisionGoodLevels (v : Place ℚ) :
    IsOpen (divisionGoodLevels D v : Set (PlaceGroupPoints ℚ GQ v)) := by
  classical
  rcases v with w | q
  · simp only [divisionGoodLevels, Subgroup.coe_top]
    exact isOpen_univ
  · by_cases hq : IsDivisionGoodPlace D q
    · rw [divisionGoodLevels_of_isDivisionGoodPlace D hq]
      exact isOpen_divisionRationalChartLevel D _ _ (divisionGoodChart_isIntegralIn D hq)
    · simp only [divisionGoodLevels, hq, ↓reduceDIte, Subgroup.coe_top]
      exact isOpen_univ

/-- The good level at a good place is compact. -/
theorem isCompact_divisionGoodLevels {q : Global.FinitePlace ℚ} (hq : IsDivisionGoodPlace D q) :
    IsCompact (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) := by
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq]
  exact isCompact_divisionRationalChartLevel D _ _ (divisionGoodChart_isIntegralIn D hq)

/-- The local twist preserves every good level. -/
theorem divisionRationalLocalTwist_mem_divisionGoodLevels (v : Place ℚ)
    {y : PlaceGroupPoints ℚ GQ v} (hy : y ∈ divisionGoodLevels D v) :
    divisionRationalLocalTwist D v y ∈ divisionGoodLevels D v := by
  classical
  rcases v with w | q
  · exact Subgroup.mem_top _
  · by_cases hq : IsDivisionGoodPlace D q
    · rw [divisionGoodLevels_of_isDivisionGoodPlace D hq] at hy ⊢
      obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
      exact divisionRationalLocalTwist_mem_chartLevel D _ hy
    · simp only [divisionGoodLevels, hq, ↓reduceDIte]
      exact Subgroup.mem_top _

/-- **Openness away from any set of places.** For every set `T` of places of `ℚ`, the adelic
points of `G_ℚ` whose components outside `T` lie in the good levels form an open set. -/
theorem isOpen_forall_atPlace_mem_divisionGoodLevels (T : Set (Place ℚ)) :
    IsOpen {x : AdelicGroupPoints ℚ GQ | ∀ i, i ∉ T → atPlace ℚ GQ i x ∈ divisionGoodLevels D i} := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  obtain ⟨a, ha⟩ := exists_unitCoordinate_regularFunctions D.rationalBasis
    (divisionIntegralBasis F A)
  refine isOpen_forall_atPlace_mem ℚ GQ (fun i => (divisionGoodLevels D i : Set _))
    (isOpen_divisionGoodLevels D) a ?_ T
  filter_upwards [eventually_isDivisionGoodPlace D] with q hq y
  have hc := divisionGoodChart_isIntegralIn D hq
  rw [SetLike.mem_coe, divisionGoodLevels_of_isDivisionGoodPlace D hq,
    mem_divisionRationalChartLevel_iff, Submonoid.mem_units_iff, Subring.mem_toSubmonoid,
    Subring.mem_toSubmonoid, mem_divisionChartOrder_iff D _ _ hc,
    mem_divisionChartOrder_iff D _ _ hc]
  simp only [Prod.forall, Bool.forall_bool, ha, Bool.false_eq_true, ↓reduceIte]
  exact and_comm

/-- The good units of `G_ℚ(𝔸_ℚ)^T`: the points trivial at `T` whose components outside `T` lie
in the good levels, as an open subgroup. -/
def divisionAwayUnits (T : Finset (Place ℚ)) : OpenSubgroup (awayKernel ℚ GQ T) :=
  awayUnitOpenSubgroup (divisionGoodLevels D)
    (isOpen_forall_atPlace_mem_divisionGoodLevels D (T : Set (Place ℚ)))

theorem mem_divisionAwayUnits {T : Finset (Place ℚ)} (x : awayKernel ℚ GQ T) :
    x ∈ divisionAwayUnits D T ↔
      ∀ i ∉ T, atPlace ℚ GQ i (x : AdelicGroupPoints ℚ GQ) ∈ divisionGoodLevels D i :=
  Iff.rfl

theorem coe_divisionAwayUnits (T : Finset (Place ℚ)) :
    ((divisionAwayUnits D T : Subgroup (awayKernel ℚ GQ T))) =
      awayUnitSubgroup (divisionGoodLevels D) :=
  rfl

/-- The finite set of places of `ℚ` made of the infinite place and the finite places that are
not good. -/
def divisionBadPlaces : Finset (Place ℚ) :=
  ((Set.finite_range (Sum.inl : Global.InfinitePlace ℚ → Place ℚ)).union
    ((Filter.eventually_cofinite.mp (eventually_isDivisionGoodPlace D)).image
      (Sum.inr : Global.FinitePlace ℚ → Place ℚ))).toFinset

theorem inl_mem_divisionBadPlaces (w : Global.InfinitePlace ℚ) : (.inl w : Place ℚ) ∈ divisionBadPlaces D := by
  rw [divisionBadPlaces, Set.Finite.mem_toFinset]
  exact Or.inl ⟨w, rfl⟩

/-- A place outside `divisionBadPlaces D` is a good finite place. -/
theorem exists_isDivisionGoodPlace_of_not_mem {i : Place ℚ} (hi : i ∉ divisionBadPlaces D) :
    ∃ q : Global.FinitePlace ℚ, i = .inr q ∧ IsDivisionGoodPlace D q := by
  rcases i with w | q
  · exact (hi (inl_mem_divisionBadPlaces D w)).elim
  · refine ⟨q, rfl, ?_⟩
    by_contra hq
    apply hi
    rw [divisionBadPlaces, Set.Finite.mem_toFinset]
    exact Or.inr ⟨q, hq, rfl⟩

/-- **Compactness.** If `T` contains the infinite place and the finite places that are not good,
the good units of `G_ℚ(𝔸_ℚ)^T` form a compact set. -/
theorem isCompact_divisionAwayUnits {T : Finset (Place ℚ)} (hT : divisionBadPlaces D ⊆ T) :
    IsCompact (divisionAwayUnits D T : Set (awayKernel ℚ GQ T)) := by
  refine isCompact_awayUnitSubgroup (divisionGoodLevels D)
    (isUniformlyIntegral_divisionGoodLevels D) fun i hi => ?_
  obtain ⟨q, rfl, hq⟩ := exists_isDivisionGoodPlace_of_not_mem D fun h => hi (hT h)
  exact isCompact_divisionGoodLevels D hq

/-- The twist of `G_ℚ(𝔸_ℚ)^T`. -/
abbrev divisionAwayTwist (T : Finset (Place ℚ)) : awayKernel ℚ GQ T →* awayKernel ℚ GQ T :=
  awayKernelTwist (divisionRationalAdelicTwist D) (divisionRationalLocalTwist D)
    (divisionRationalAdelicTwist_atPlace D)

theorem continuous_divisionAwayTwist (T : Finset (Place ℚ)) :
    Continuous (divisionAwayTwist D T) :=
  continuous_awayKernelTwist _ _ _ (continuous_divisionRationalAdelicTwist D)

/-- The twist preserves the good units of `G_ℚ(𝔸_ℚ)^T`. -/
theorem divisionAwayTwist_mem_divisionAwayUnits {T : Finset (Place ℚ)} {x : awayKernel ℚ GQ T}
    (hx : x ∈ divisionAwayUnits D T) : divisionAwayTwist D T x ∈ divisionAwayUnits D T := by
  intro i hi
  rw [awayKernelTwist_coe, divisionRationalAdelicTwist_atPlace]
  exact divisionRationalLocalTwist_mem_divisionGoodLevels D i (hx i hi)

/-- **The twisted coset condition away from a finite set.** Let `a ∈ Aˣ` have twisted norm
`a σ(a)⁻¹` with separable reduced characteristic polynomial over `F`. There is a finite set `S`
of places of `ℚ` such that for every finite `T ⊇ S` and every `δ ∈ G_ℚ(𝔸_ℚ)^T` whose
components outside `T` are the points with coordinates `1 ⊗ a`, `δ` is a good unit and satisfies
the twisted coset condition for the good units. -/
theorem exists_finset_isTwistedCosetCondition_divisionAwayUnits
    [Algebra.IsCentral F A] [IsSimpleRing A] (a : Aˣ)
    (hreg : (reducedCharpoly F A ((D.rationalInvolution.twistedNorm a : Aˣ) : A)).Separable) :
    ∃ S : Finset (Place ℚ), ∀ T : Finset (Place ℚ), S ⊆ T → ∀ δ : awayKernel ℚ GQ T,
      (∀ i ∉ T, atPlace ℚ GQ i (δ : AdelicGroupPoints ℚ GQ) = divisionRationalLocalPoint D i a) →
      δ ∈ divisionAwayUnits D T ∧
        IsTwistedCosetCondition (divisionAwayTwist D T) δ
          (divisionAwayUnits D T : Set (awayKernel ℚ GQ T)) := by
  have hfin := Filter.eventually_cofinite.mp
    (eventually_isTwistedCosetCondition_divisionGoodLevels D a hreg)
  refine ⟨((Set.finite_range (Sum.inl : Global.InfinitePlace ℚ → Place ℚ)).union
    (hfin.image (Sum.inr : Global.FinitePlace ℚ → Place ℚ))).toFinset, fun T hST δ hδ => ?_⟩
  have hgood : ∀ i ∉ T, atPlace ℚ GQ i (δ : AdelicGroupPoints ℚ GQ) ∈ divisionGoodLevels D i ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D i)
        (atPlace ℚ GQ i (δ : AdelicGroupPoints ℚ GQ))
        (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)) := by
    intro i hi
    rw [hδ i hi]
    rcases i with w | q
    · exact (hi (hST (by
        rw [Set.Finite.mem_toFinset]
        exact Or.inl ⟨w, rfl⟩))).elim
    · by_contra hq
      exact hi (hST (by
        rw [Set.Finite.mem_toFinset]
        exact Or.inr ⟨q, hq, rfl⟩))
  exact ⟨fun i hi => (hgood i hi).1,
    isTwistedCosetCondition_awayUnit (divisionGoodLevels D) (divisionRationalAdelicTwist D)
      (divisionRationalLocalTwist D) (divisionRationalAdelicTwist_atPlace D)
      (isUniformlyIntegral_divisionGoodLevels D) δ fun i hi => (hgood i hi).2⟩

end AwayUnits

section RationalPoints

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local instance : TopologicalSpace (Adeles ℚ ⊗[ℚ] A) := moduleTopology (Adeles ℚ) _
local instance : IsModuleTopology (Adeles ℚ) (Adeles ℚ ⊗[ℚ] A) := ⟨rfl⟩
local instance : TopologicalSpace (Adeles E ⊗[E] A) := moduleTopology (Adeles E) _
local instance : IsModuleTopology (Adeles E) (Adeles E ⊗[E] A) := ⟨rfl⟩

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D

/-- The rational adelic coordinates of the image of a rational point are `1 ⊗ a` for its unit
`a`. -/
theorem rcoord_divisionRationalAdelicEquiv_rational (x : RationalGroupPoints F Gd) :
    FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))
        (divisionRationalAdelicEquiv D (AdelicGroupPoints.rational F Gd x)) =
      AlgebraInvolution.baseChangeUnit (k := ℚ) (Adeles ℚ) (divisionRationalUnitsEquiv A x) := by
  apply (divisionRationalAdelicUnits (E := E) (F := F) (A := A)).injective
  rw [divisionRationalAdelicUnits_rcoord, divisionAdelicTensorUnitsEquiv_rational]
  apply Units.ext
  rw [divisionRationalAdelicUnits_val, AlgebraInvolution.baseChangeUnit_val,
    AlgebraInvolution.baseChangeUnit_val, rationalTensorAdelesEquiv_tmul, map_one]

/-- **Components of rational points.** The component at a place `v` of `ℚ` of the image in
`G_ℚ(𝔸_ℚ)` of a rational point of the division group is the point of `G_ℚ(ℚ_v)` with coordinates
`1 ⊗ a`, for the unit `a` of the rational point. -/
theorem atPlace_divisionRationalAdelicEquiv_rational (v : Place ℚ)
    (x : RationalGroupPoints F Gd) :
    atPlace ℚ GQ v (divisionRationalAdelicEquiv D (AdelicGroupPoints.rational F Gd x)) =
      divisionRationalLocalPoint D v (divisionRationalUnitsEquiv A x) := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  rw [affinePointsEquiv_atPlace, rcoord_divisionRationalAdelicEquiv_rational,
    affinePointsEquiv_divisionRationalLocalPoint]
  apply Units.ext
  change AlgebraInvolution.changeCoefficients (A := A) (adeleProjection ℚ v)
      ((1 : Adeles ℚ) ⊗ₜ[ℚ] ((divisionRationalUnitsEquiv A x : Aˣ) : A)) =
    (1 : placeCompletion ℚ v) ⊗ₜ[ℚ] ((divisionRationalUnitsEquiv A x : Aˣ) : A)
  rw [AlgebraInvolution.changeCoefficients_tmul, map_one]

end RationalPoints

end Langlands.Shimura.HarrisClozel
