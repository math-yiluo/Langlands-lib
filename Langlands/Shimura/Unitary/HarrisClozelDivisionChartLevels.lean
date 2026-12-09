import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalPlaces
import Langlands.Shimura.Unitary.LinearLevelUnitTwistedOrbital
import Langlands.Shimura.Unitary.KottwitzGoodPrimesProof

/-! # The Harris division group over `ℚ` at good primes

Let `G_ℚ` be the unit group of `A` over `ℚ` (`divisionRationalGroup`), on which the twist of the
Harris division group acts place by place over `ℚ`. At a finite place `q` of `ℚ` with an
unramified chart `c`, the level `divisionRationalChartLevel D c` of `G_ℚ(ℚ_q)` is the group of
points whose coordinates in `(ℚ_q ⊗_ℚ A)ˣ` are units of the order `divisionChartOrder D c`, the
preimage of `∏_{w ∣ q} M_n(O_w)` under the chart. When the chart is integral in a rational basis
`b` of `A`, the order is the `b`-lattice, the level is compact and open, and `G_ℚ(ℚ_q)` is
locally compact. At a rational prime `p`, the matrix coordinates
`divisionRationalChartUnits D c : G_ℚ(ℚ_p) ≃* ∏_{w ∣ p} GL_n(K_w)` carry the local twist to
`chartTwist c` and the level to `linearLevel = ∏_{w ∣ p} GL_n(O_w)`. For a point whose coordinates
satisfy `IsIntegralTwistedRegular c`, the twisted coset condition holds for this level at a prime
unramified in the CM field (`isTwistedCosetCondition_divisionRationalChartLevel`), and the twisted
orbital integral of the indicator of the level is the volume quotient `μ_G(K) / μ_C(C ∩ K)`
(`twistedOrbitalIntegral_divisionRationalChartLevel`). Charts integral in a fixed rational basis
exist at all but finitely many primes (`exists_finset_integralUnramifiedChart`). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Topology
open MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.TraceFormula Langlands.QuotientIntegration
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified KottwitzUnramified.PadicCharts UnitaryFundamentalLemma

section Transport

variable {G H : Type*} [Group G] [Group H]

/-- Twisted coset conditions pull back along isomorphisms intertwining the twists. -/
theorem isTwistedCosetCondition_comap (e : G ≃* H) {θ : G →* G} {θ' : H →* H}
    (he : ∀ x, e (θ x) = θ' (e x)) {δ : G} {K : Set H}
    (h : IsTwistedCosetCondition θ' (e δ) K) :
    IsTwistedCosetCondition θ δ (e ⁻¹' K) := by
  intro x hx
  have hx' : (e x)⁻¹ * e δ * θ' (e x) ∈ K := by
    rw [← he, ← map_inv, ← map_mul, ← map_mul]
    exact hx
  obtain ⟨c, hc, k, hk, hxk⟩ := h (e x) hx'
  refine ⟨e.symm c, ?_, e.symm k, ?_, ?_⟩
  · rw [mem_twistedCentralizer] at hc ⊢
    apply e.injective
    rw [map_mul, map_mul, map_inv, he, MulEquiv.apply_symm_apply]
    exact hc
  · rw [Set.mem_preimage, MulEquiv.apply_symm_apply]
    exact hk
  · apply e.injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hxk

end Transport

section ChartLevels

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D

section Place

variable {q : Global.FinitePlace ℚ} (c : UnramifiedChart D.toSecondKindInvolution q n)

/-- The order `∏_{w ∣ q} M_n(O_w)` pulled back to `ℚ_q ⊗_ℚ A` by the charts of `c`. -/
def divisionChartOrder : Subring (placeCompletion ℚ (.inr q) ⊗[ℚ] A) :=
  (integralMatrices F q n).comap (chartEquiv c.charts).toRingHom

/-- The level of `G_ℚ(ℚ_q)` given by the chart `c`: the points whose coordinates in
`(ℚ_q ⊗_ℚ A)ˣ` are units of the chart order. -/
def divisionRationalChartLevel : Subgroup (PlaceGroupPoints ℚ GQ (.inr q)) :=
  (divisionChartOrder D c).toSubmonoid.units.comap
    (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q))).toMonoidHom

theorem mem_divisionRationalChartLevel_iff (y : PlaceGroupPoints ℚ GQ (.inr q)) :
    y ∈ divisionRationalChartLevel D c ↔
      FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q)) y ∈
        (divisionChartOrder D c).toSubmonoid.units :=
  Iff.rfl

end Place


section Topology

private local instance (v : Place ℚ) : TopologicalSpace (placeCompletion ℚ v ⊗[ℚ] A) :=
  moduleTopology (placeCompletion ℚ v) _
private local instance (v : Place ℚ) : IsModuleTopology (placeCompletion ℚ v)
    (placeCompletion ℚ v ⊗[ℚ] A) := ⟨rfl⟩
private local instance (v : Place ℚ) : ContinuousAdd (placeCompletion ℚ v ⊗[ℚ] A) :=
  IsModuleTopology.toContinuousAdd (placeCompletion ℚ v) _

variable {q : Global.FinitePlace ℚ} (c : UnramifiedChart D.toSecondKindInvolution q n)
  {I : Type*} [Fintype I] (b : Module.Basis I ℚ A)

/-- The coordinates in a rational basis, as a homeomorphism `ℚ_v ⊗_ℚ A ≃ₜ (I → ℚ_v)`. -/
private def coordinateHomeomorph (v : Place ℚ) :
    (placeCompletion ℚ v ⊗[ℚ] A) ≃ₜ (I → placeCompletion ℚ v) :=
  let e := (b.baseChange (placeCompletion ℚ v)).equivFun
  { toEquiv := e.toEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

private theorem coordinateHomeomorph_apply (v : Place ℚ) (x : placeCompletion ℚ v ⊗[ℚ] A)
    (i : I) : coordinateHomeomorph b v x i = (b.baseChange (placeCompletion ℚ v)).repr x i :=
  rfl

/-- With a chart integral in `b`, the chart order is the lattice of elements with integral
`b`-coordinates. -/
theorem mem_divisionChartOrder_iff (hc : c.isIntegralIn b)
    (x : placeCompletion ℚ (.inr q) ⊗[ℚ] A) :
    x ∈ divisionChartOrder D c ↔
      ∀ i, (b.baseChange (placeCompletion ℚ (.inr q))).repr x i ∈
        q.adicCompletionIntegers ℚ :=
  hc x

private theorem divisionChartOrder_eq (hc : c.isIntegralIn b) :
    (divisionChartOrder D c : Set (placeCompletion ℚ (.inr q) ⊗[ℚ] A)) =
      coordinateHomeomorph b (.inr q) ⁻¹'
        Set.pi Set.univ fun _ => (q.adicCompletionIntegers ℚ :
          Set (q.adicCompletion ℚ)) := by
  ext x
  rw [SetLike.mem_coe, mem_divisionChartOrder_iff D c b hc, Set.mem_preimage, Set.mem_univ_pi]
  simp only [coordinateHomeomorph_apply]
  rfl

/-- With a chart integral in `b`, the chart order is open. -/
theorem isOpen_divisionChartOrder (hc : c.isIntegralIn b) :
    IsOpen (divisionChartOrder D c :
      Set (placeCompletion ℚ (.inr q) ⊗[ℚ] A)) := by
  have h : IsOpen (q.adicCompletionIntegers ℚ :
      Set (q.adicCompletion ℚ)) :=
    Valued.isOpen_valuationSubring (q.adicCompletion ℚ)
  rw [divisionChartOrder_eq D c b hc]
  exact (isOpen_set_pi Set.finite_univ fun _ _ => h).preimage
    (coordinateHomeomorph b _).continuous

/-- With a chart integral in `b`, the chart order is compact. -/
theorem isCompact_divisionChartOrder (hc : c.isIntegralIn b) :
    IsCompact (divisionChartOrder D c :
      Set (placeCompletion ℚ (.inr q) ⊗[ℚ] A)) := by
  rw [divisionChartOrder_eq D c b hc]
  exact (coordinateHomeomorph b _).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_adicCompletionIntegers ℚ q)

/-- The chart level is the preimage of the units of the chart order. -/
private theorem divisionRationalChartLevel_eq :
    (divisionRationalChartLevel D c :
      Set (PlaceGroupPoints ℚ GQ (.inr q))) =
      (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
        (placeCompletion ℚ (.inr q)) :
          PlaceGroupPoints ℚ GQ (.inr q) →
            (placeCompletion ℚ (.inr q) ⊗[ℚ] A)ˣ) ⁻¹'
        ((divisionChartOrder D c).toSubmonoid.units : Set _) :=
  Set.ext fun y => mem_divisionRationalChartLevel_iff D c y

/-- With a chart integral in `b`, the chart level is open. -/
theorem isOpen_divisionRationalChartLevel (hc : c.isIntegralIn b) :
    IsOpen (divisionRationalChartLevel D c :
      Set (PlaceGroupPoints ℚ GQ (.inr q))) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  let _ : IsTopologicalRing (placeCompletion ℚ (.inr q) ⊗[ℚ] A) :=
    IsModuleTopology.isTopologicalRing (placeCompletion ℚ (.inr q)) _
  let e : PlaceGroupPoints ℚ GQ (.inr q) ≃ₜ*
      (placeCompletion ℚ (.inr q) ⊗[ℚ] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis
      (R := placeCompletion ℚ (.inr q))
  rw [divisionRationalChartLevel_eq]
  exact (Submonoid.isOpen_units (isOpen_divisionChartOrder D c b hc)).preimage e.continuous

/-- With a chart integral in `b`, the chart level is compact. -/
theorem isCompact_divisionRationalChartLevel (hc : c.isIntegralIn b) :
    IsCompact (divisionRationalChartLevel D c :
      Set (PlaceGroupPoints ℚ GQ (.inr q))) := by
  rw [divisionRationalChartLevel_eq]
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  let _ : IsTopologicalRing (placeCompletion ℚ (.inr q) ⊗[ℚ] A) :=
    IsModuleTopology.isTopologicalRing (placeCompletion ℚ (.inr q)) _
  have : T2Space (placeCompletion ℚ (.inr q) ⊗[ℚ] A) :=
    (coordinateHomeomorph b (.inr q)).isEmbedding.t2Space
  let e : PlaceGroupPoints ℚ GQ (.inr q) ≃ₜ*
      (placeCompletion ℚ (.inr q) ⊗[ℚ] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis
      (R := placeCompletion ℚ (.inr q))
  exact e.toHomeomorph.isCompact_preimage.mpr
    (Submonoid.units_isCompact (isCompact_divisionChartOrder D c b hc))

/-- With a chart integral in some rational basis, `G_ℚ(ℚ_q)` is locally compact. -/
theorem divisionRationalPlace_locallyCompactSpace (hc : c.isIntegralIn b) :
    LocallyCompactSpace (PlaceGroupPoints ℚ GQ (.inr q)) :=
  (isCompact_divisionRationalChartLevel D c b hc).locallyCompactSpace_of_mem_nhds_of_group
    ((isOpen_divisionRationalChartLevel D c b hc).mem_nhds (one_mem _))

/-- `G_ℚ(ℚ_v)` is second countable at every finite place. -/
theorem divisionRationalPlace_secondCountableTopology (v : Global.FinitePlace ℚ) :
    SecondCountableTopology (PlaceGroupPoints ℚ GQ (.inr v)) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  have : SecondCountableTopology (placeCompletion ℚ (.inr v)) :=
    finiteCompletion_secondCountableTopology ℚ v
  have : SecondCountableTopology (placeCompletion ℚ (.inr v) ⊗[ℚ] A) :=
    (coordinateHomeomorph D.rationalBasis (.inr v)).secondCountableTopology
  have : SecondCountableTopology (placeCompletion ℚ (.inr v) ⊗[ℚ] A)ᵐᵒᵖ :=
    TopologicalSpace.secondCountableTopology_induced _ _ MulOpposite.unop
  have : SecondCountableTopology (placeCompletion ℚ (.inr v) ⊗[ℚ] A)ˣ :=
    TopologicalSpace.secondCountableTopology_induced _ _
      (Units.embedProduct (placeCompletion ℚ (.inr v) ⊗[ℚ] A))
  let e : PlaceGroupPoints ℚ GQ (.inr v) ≃ₜ* (placeCompletion ℚ (.inr v) ⊗[ℚ] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := placeCompletion ℚ (.inr v))
  exact e.toHomeomorph.secondCountableTopology

end Topology

section Prime

variable {p : ℕ} [Fact p.Prime]
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The matrix coordinates of `G_ℚ(ℚ_p)` in the charts of `c`: the coordinates in
`(ℚ_p ⊗_ℚ A)ˣ` followed by the chart isomorphism `ℚ_p ⊗_ℚ A ≃ ∏_{w ∣ p} M_n(K_w)`. -/
def divisionRationalChartUnits :
    PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)) ≃* LinearPoints F n p :=
  (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
    (placeCompletion ℚ (.inr (rationalPrimePlace p)))).trans
    (Units.mapEquiv (chartEquiv c.charts).toMulEquiv)

theorem linearUnit_divisionRationalChartUnits
    (y : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p))) :
    linearUnit c (divisionRationalChartUnits D c y) =
      FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
        (placeCompletion ℚ (.inr (rationalPrimePlace p))) y :=
  Units.ext ((chartEquiv c.charts).symm_apply_apply _)

/-- **The chart coordinates intertwine the twists.** The coordinates of the local twist of a
point of `G_ℚ(ℚ_p)` are `chartTwist c` of its coordinates. -/
theorem divisionRationalChartUnits_localTwist
    (y : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p))) :
    divisionRationalChartUnits D c (divisionRationalLocalTwist D (.inr (rationalPrimePlace p)) y) =
      chartTwist c (divisionRationalChartUnits D c y) := by
  rw [chartTwist, MonoidHom.comp_apply, MonoidHom.comp_apply,
    linearUnit_divisionRationalChartUnits]
  change Units.map (chartEquiv c.charts).toMonoidHom
      (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
        (placeCompletion ℚ (.inr (rationalPrimePlace p)))
        (divisionRationalLocalTwist D (.inr (rationalPrimePlace p)) y)) = _
  rw [affinePointsEquiv_divisionRationalLocalTwist]
  rfl

/-- A point lies in the chart level exactly when its matrix coordinates lie in
`linearLevel = ∏_{w ∣ p} GL_n(O_w)`. -/
theorem mem_divisionRationalChartLevel_iff_linearLevel
    (y : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p))) :
    y ∈ divisionRationalChartLevel D c ↔ divisionRationalChartUnits D c y ∈ linearLevel F n p := by
  rw [mem_divisionRationalChartLevel_iff, linearLevel, Submonoid.mem_units_iff,
    Submonoid.mem_units_iff]
  rfl

private theorem divisionRationalChartLevel_coe_eq :
    (divisionRationalChartLevel D c : Set (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))) =
      divisionRationalChartUnits D c ⁻¹' (linearLevel F n p : Set (LinearPoints F n p)) :=
  Set.ext fun y => mem_divisionRationalChartLevel_iff_linearLevel D c y

/-- **The twisted coset condition at a good prime.** At a prime unramified in the CM field, if
the matrix coordinates of `y ∈ G_ℚ(ℚ_p)` satisfy `IsIntegralTwistedRegular c`, every `x` with
`x⁻¹ y θ(x)` in the chart level is `c' k` with `c'` in the twisted centralizer of `y` and `k` in
the chart level, for the local twist `θ`. -/
theorem isTwistedCosetCondition_divisionRationalChartLevel
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F)
    {y : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p))}
    (hy : IsIntegralTwistedRegular c (divisionRationalChartUnits D c y)) :
    IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr (rationalPrimePlace p))) y
      (divisionRationalChartLevel D c :
        Set (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))) := by
  rw [divisionRationalChartLevel_coe_eq]
  exact isTwistedCosetCondition_comap (divisionRationalChartUnits D c)
    (divisionRationalChartUnits_localTwist D c)
    (isTwistedCosetCondition_chartTwist_linearLevel c hunr hy)

/-- The local twist preserves the chart level. -/
theorem divisionRationalLocalTwist_mem_chartLevel
    {y : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p))}
    (hy : y ∈ divisionRationalChartLevel D c) :
    divisionRationalLocalTwist D (.inr (rationalPrimePlace p)) y ∈
      divisionRationalChartLevel D c := by
  rw [mem_divisionRationalChartLevel_iff_linearLevel] at hy ⊢
  rw [divisionRationalChartUnits_localTwist]
  exact chartTwist_mem_linearLevel c hy

variable {I : Type*} [Fintype I] (b : Module.Basis I ℚ A)


set_option linter.overlappingInstances false in
/-- **The unit twisted orbital integral at a good prime.** Let `p` be unramified in the CM field,
`c` a chart integral in a rational basis `b`, and `y ∈ G_ℚ(ℚ_p)` with matrix coordinates
satisfying `IsIntegralTwistedRegular c`. For Haar measures `μG`, `μC` on `G_ℚ(ℚ_p)` and on the
twisted centralizer `C` of `y` (with `μC` regular and right invariant) and a compatible quotient
measure `ν`, the twisted orbital integral at `y` of the indicator of the chart level `K` is
`μG(K) / μC(C ∩ K)`. -/
theorem twistedOrbitalIntegral_divisionRationalChartLevel
    (hunr : IsUnramifiedAt (rationalPrimePlace p) F) (hc : c.isIntegralIn b)
    {y : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p))}
    (hy : IsIntegralTwistedRegular c (divisionRationalChartUnits D c y))
    [MeasurableSpace (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))]
    [BorelSpace (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))]
    [MeasurableSpace (twistedCentralizer (divisionRationalLocalTwist D
      (.inr (rationalPrimePlace p))) y)]
    [BorelSpace (twistedCentralizer (divisionRationalLocalTwist D
      (.inr (rationalPrimePlace p))) y)]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (divisionRationalLocalTwist D
      (.inr (rationalPrimePlace p))) y))]
    [BorelSpace (LeftQuotient (twistedCentralizer (divisionRationalLocalTwist D
      (.inr (rationalPrimePlace p))) y))]
    (μG : Measure (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))) [IsHaarMeasure μG]
    (μC : Measure (twistedCentralizer (divisionRationalLocalTwist D
      (.inr (rationalPrimePlace p))) y)) [IsHaarMeasure μC] [μC.Regular]
    [IsMulRightInvariant μC]
    (ν : Measure (LeftQuotient (twistedCentralizer (divisionRationalLocalTwist D
      (.inr (rationalPrimePlace p))) y)))
    (hν : IsCompatible (twistedCentralizer (divisionRationalLocalTwist D
      (.inr (rationalPrimePlace p))) y) μG μC ν) :
    twistedOrbitalIntegral (divisionRationalLocalTwist D (.inr (rationalPrimePlace p))) y ν
        ((divisionRationalChartLevel D c :
          Set (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))).indicator
            fun _ => (1 : ℂ)) =
      (((μG (divisionRationalChartLevel D c :
          Set (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))) /
        μC (Subtype.val ⁻¹' (divisionRationalChartLevel D c :
          Set (PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))))).toReal : ℝ) : ℂ) := by
  have := divisionRationalPlace_locallyCompactSpace D c b hc
  have := divisionRationalPlace_secondCountableTopology D (rationalPrimePlace p)
  exact twistedOrbitalIntegral_unit_of_coset
    (divisionRationalLocalTwist D (.inr (rationalPrimePlace p)))
    (continuous_divisionRationalLocalTwist D _) y
    ⟨divisionRationalChartLevel D c, isOpen_divisionRationalChartLevel D c b hc⟩
    (isCompact_divisionRationalChartLevel D c b hc)
    (fun _ hk => divisionRationalLocalTwist_mem_chartLevel D c hk) hy.1 μG μC ν hν
    (isTwistedCosetCondition_divisionRationalChartLevel D c hunr hy)
end Prime

end ChartLevels

section IntegralCharts

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- **Integral unramified charts at almost all places.** For all but finitely many finite places
`q` of `ℚ`, the CM field is unramified at `q` and some unramified chart at `q` is integral in the
rational basis `(integralBasis F).smulTower (Module.finBasis F A)` of `A`. -/
theorem eventually_integralUnramifiedChart :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, IsUnramifiedAt q F ∧
      ∃ c : UnramifiedChart D.toSecondKindInvolution q n,
        c.isIntegralIn ((integralBasis F).smulTower (Module.finBasis F A)) := by
  classical
  have : Module.Finite ℚ A := Module.Finite.trans F A
  let : Algebra.IsCentral F A := D.central
  let : IsSimpleRing A := D.simple
  let b := Module.finBasis F A
  have hsplit := eventually_all_placesAbove (eventually_integralSplitCharts b
    (by simpa only [pow_two] using D.dimension))
  have htwo := eventually_all_placesAbove (eventually_integralCoefficients ((2 : F)⁻¹))
  have hb := eventually_all_placesAbove (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_integralCoefficients (b.repr (D.involution (b i)) j))
  filter_upwards [eventually_ramificationIdx_eq_one ℚ F, hsplit, htwo, hb] with q h₁ h₂ h₃ h₄
  have hunram : IsUnramifiedAt q F := fun w => h₁ w.1 w.2
  obtain ⟨c, hc⟩ := exists_integralUnramifiedChart D.toSecondKindInvolution b
    (zero_lt_one.trans D.rank_gt_one) hunram h₃ h₄ h₂
  refine ⟨hunram, c, fun x => ?_⟩
  change (∀ w : FinitePlacesAbove F q,
    c.charts w (PlaceTensor.placeTensorEquiv q A x w) ∈
      (w.1.adicCompletionIntegers F).toSubring.matrix) ↔ _
  rw [integralCoordinates_iff_places q b x]
  exact ⟨fun h w => (hc w _).mp (h w), fun h w => (hc w _).mpr (h w)⟩

/-- **Integral unramified charts at almost all primes.** There is a finite set `S` of natural
numbers such that at every prime `p ∉ S` the CM field is unramified and some unramified chart at
`p` is integral in the rational basis `(integralBasis F).smulTower (Module.finBasis F A)`. -/
theorem exists_finset_integralUnramifiedChart :
    ∃ S : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S →
      IsUnramifiedAt (rationalPrimePlace p) F ∧
        ∃ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n,
          c.isIntegralIn ((integralBasis F).smulTower (Module.finBasis F A)) := by
  classical
  let bad := (eventually_cofinite.mp (eventually_integralUnramifiedChart D)).toFinset
  let e : Global.FinitePlace ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  refine ⟨bad.image (fun v => (e v).1), fun p _ hp => ?_⟩
  by_contra h
  exact hp (Finset.mem_image.mpr ⟨rationalPrimePlace p, (Set.Finite.mem_toFinset _).mpr h,
    congrArg Subtype.val (e.apply_symm_apply ⟨p, Fact.out⟩)⟩)

end IntegralCharts


end Langlands.Shimura.HarrisClozel
