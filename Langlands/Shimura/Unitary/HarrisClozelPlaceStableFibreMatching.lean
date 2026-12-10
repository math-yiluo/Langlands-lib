import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryMatching
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # Stable matching on a regular twisted norm fibre at a place of `ℚ`

Let `a ∈ Aˣ` be unitary and regular. At a place `v` of `ℚ`, all points `y ∈ G_ℚ(ℚ_v)` with
`y θ_v(y) = 1 ⊗ a` have the same twisted centralizer. The predicate
`IsPlaceStableFibreMatching` says that the sum of the twisted orbital integrals of a local
function `φ` over representatives of the twisted classes of this fibre equals the sum of the
orbital integrals of a local function `f` over representatives of the conjugacy classes of the
points of `G₀(ℚ_v)` whose image is conjugate to `1 ⊗ a`, for one centralizer measure carried to
all representatives. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

/-- Carrying a right-invariant measure along an equality of subgroups keeps right invariance. -/
local instance instIsMulRightInvariantTransportOrbitSubgroupMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G} (h : H' = H) (m0 : Measure H)
    [m0.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h m0).IsMulRightInvariant :=
  transportOrbitSubgroupMeasure_isMulRightInvariant h m0

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- The points `y` of `G_ℚ(ℚ_v)` with `y θ_v(y) = 1 ⊗ a`. -/
def placeTwistedFibre (a : Aˣ) (v : Place ℚ) : Set (PlaceGroupPoints ℚ GQ v) :=
  {y | y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a}

/-- The points of `G₀(ℚ_v)` whose image in `G_ℚ(ℚ_v)` is conjugate to `1 ⊗ a`. -/
def placeUnitaryStableSet (a : Aˣ) (v : Place ℚ) : Set (PlaceGroupPoints ℚ G₀ v) :=
  {y' | ∃ g : PlaceGroupPoints ℚ GQ v,
    (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y' =
      g⁻¹ * divisionRationalLocalPoint D v a * g}

/-- **One twisted centralizer on a local fibre.** For `a ∈ Aˣ` unitary and regular, all points of
`G_ℚ(ℚ_v)` with `y θ_v(y) = 1 ⊗ a` have the same twisted centralizer. -/
theorem twistedCentralizer_divisionRationalLocalTwist_eq {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ)
    {y y₀ : PlaceGroupPoints ℚ GQ v} (hy : y ∈ placeTwistedFibre D a v)
    (hy₀ : y₀ ∈ placeTwistedFibre D a v) :
    twistedCentralizer (divisionRationalLocalTwist D v) y =
      twistedCentralizer (divisionRationalLocalTwist D v) y₀ := by
  ext c
  rw [mem_twistedCentralizer_divisionRationalLocalTwist_iff D ha hreg v hy,
    mem_twistedCentralizer_divisionRationalLocalTwist_iff D ha hreg v hy₀]

/-- **Stable matching on a regular twisted norm fibre at a place.** Let `a ∈ Aˣ` be unitary and
regular, `y₀` a point of the local fibre `placeTwistedFibre D a v`, `rD` representatives of the
`θ_v`-twisted classes of points of that fibre, and `rU` representatives of the conjugacy classes
of points of `placeUnitaryStableSet D a v`, the image of `rU.rep l` being
`(gU l)⁻¹ (1 ⊗ a) (gU l)`. With local measures `mG` on `G_ℚ(ℚ_v)` and `mG'` on `G₀(ℚ_v)`, the
functions `φ` and `f` match stably if, for every right-invariant Haar measure `mC` on the twisted
centralizer of `y₀`, all quotient measures `ν j` compatible with `mG` and `mC` carried to the
(equal) twisted centralizer of `rD.rep j`, and all quotient measures `ν' l` compatible with `mG'`
and the image of `mC` under the local centralizer correspondence at `rU.rep l`, the sum over `j`
of the twisted orbital integrals of `φ` at `rD.rep j` equals the sum over `l` of the orbital
integrals of `f` at `rU.rep l`. -/
def IsPlaceStableFibreMatching {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y₀ : PlaceGroupPoints ℚ GQ v}
    (hy₀ : y₀ ∈ placeTwistedFibre D a v)
    (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D v) (placeTwistedFibre D a v))
    (rU : ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D a v))
    (gU : Fin rU.count → PlaceGroupPoints ℚ GQ v)
    (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
      (rU.rep l : PlaceGroupPoints ℚ G₀ v) = (gU l)⁻¹ * divisionRationalLocalPoint D v a * gU l)
    (mG : Measure (PlaceGroupPoints ℚ GQ v)) (mG' : Measure (PlaceGroupPoints ℚ G₀ v))
    (φ : PlaceGroupPoints ℚ GQ v → ℂ) (f : PlaceGroupPoints ℚ G₀ v → ℂ) : Prop :=
  ∀ (mC : Measure (twistedCentralizer (divisionRationalLocalTwist D v) y₀))
    [mC.IsHaarMeasure] [mC.IsMulRightInvariant]
    (ν : ∀ j : Fin rD.count, Measure (LeftQuotient
      (twistedCentralizer (divisionRationalLocalTwist D v) (rD.rep j : PlaceGroupPoints ℚ GQ v))))
    (ν' : ∀ l : Fin rU.count, Measure (LeftQuotient
      (twistedCentralizer (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
        (rU.rep l : PlaceGroupPoints ℚ G₀ v)))),
    (∀ j, IsCompatible _ mG (transportOrbitSubgroupMeasure
      (twistedCentralizer_divisionRationalLocalTwist_eq D ha hreg v (rD.rep j).2 hy₀) mC)
      (ν j)) →
    (∀ l, IsCompatible _ mG'
      (Measure.map (placeFibreCentralizerEquiv D ha hreg v hy₀ (hgU l)) mC) (ν' l)) →
    ∑ j, twistedOrbitalIntegral (divisionRationalLocalTwist D v)
        (rD.rep j : PlaceGroupPoints ℚ GQ v) (ν j) φ =
      ∑ l, twistedOrbitalIntegral (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
        (rU.rep l : PlaceGroupPoints ℚ G₀ v) (ν' l) f

end Langlands.Shimura.HarrisClozel
