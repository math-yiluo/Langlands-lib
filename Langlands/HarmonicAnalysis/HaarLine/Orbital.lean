import Langlands.HarmonicAnalysis.HaarLine.Quotient
import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction

/-!
# Orbital integrals in the line of quotient measures, and `HaarFrame`

A local orbital integral integrates over the centralizer quotient `H \ G` against a quotient
measure compatible with a Haar measure `dg` on `G` and a Haar measure `dh` on the centralizer
`H`. Changing `dg` to `dg'` and `dh` to `dh'` multiplies the orbital integral by
`c(dg', dg) / c(dh', dh)`. Read in the line `Mes G ⊗ Mes(H)^*`, the orbital integral of a
function is one functional, independent of the Haar measures. The last section compares the
line `Mes G` with the Library's `HaarFrame`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure TensorProduct Langlands.QuotientIntegration
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal

namespace Langlands.HarmonicAnalysis.HaarLine

attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

universe u v w

section Orbital

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v}

/-- **Change of Haar measures in a full-centralizer orbital integral.** Let `ν` be compatible
with `(μG, μH)` and `ν'` with `(μG', μH')` on the quotient by the closed centralizer
`H = B.centralizer p`. Then for every `f`,
`B.orbitalIntegral p ν' f = (c(μG', μG) / c(μH', μH)) * B.orbitalIntegral p ν f`. -/
theorem orbitalIntegral_haar_change (B : TwistedSpace G X) (p : X)
    (hH : IsClosed (B.centralizer p : Set G)) [LocallyCompactSpace (B.centralizer p)]
    {μG μG' : Measure G} {μH μH' : Measure (B.centralizer p)} [μG.IsHaarMeasure]
    [μG'.IsHaarMeasure] [μH.IsHaarMeasure] [μH'.IsHaarMeasure] [μH.IsMulRightInvariant]
    [μH'.IsMulRightInvariant] {ν ν' : Measure (LeftQuotient (B.centralizer p))}
    (h : IsCompatible (B.centralizer p) μG μH ν) (h' : IsCompatible (B.centralizer p) μG' μH' ν')
    (f : X → ℂ) :
    B.orbitalIntegral p ν' f =
      ((haarScalarFactor μG' μG : ℂ) / haarScalarFactor μH' μH) * B.orbitalIntegral p ν f :=
  h.integral_haar_change hH h' _

/-- **Change of the ambient Haar measure** alone: the orbital integral is multiplied by
`c(μG', μG)`. -/
theorem orbitalIntegral_ambient_change (B : TwistedSpace G X) (p : X)
    (hH : IsClosed (B.centralizer p : Set G)) [LocallyCompactSpace (B.centralizer p)]
    {μG μG' : Measure G} {μH : Measure (B.centralizer p)} [μG.IsHaarMeasure]
    [μG'.IsHaarMeasure] [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {ν ν' : Measure (LeftQuotient (B.centralizer p))}
    (h : IsCompatible (B.centralizer p) μG μH ν) (h' : IsCompatible (B.centralizer p) μG' μH ν')
    (f : X → ℂ) :
    B.orbitalIntegral p ν' f = (haarScalarFactor μG' μG : ℂ) * B.orbitalIntegral p ν f := by
  rw [orbitalIntegral_haar_change B p hH h h' f, haarScalarFactor_self, NNReal.coe_one,
    Complex.ofReal_one, div_one]

/-- **Change of the centralizer Haar measure** alone: the orbital integral is multiplied by
`c(μH', μH)⁻¹`. -/
theorem orbitalIntegral_centralizer_change (B : TwistedSpace G X) (p : X)
    (hH : IsClosed (B.centralizer p : Set G)) [LocallyCompactSpace (B.centralizer p)]
    {μG : Measure G} {μH μH' : Measure (B.centralizer p)} [μG.IsHaarMeasure]
    [μH.IsHaarMeasure] [μH'.IsHaarMeasure] [μH.IsMulRightInvariant]
    [μH'.IsMulRightInvariant] {ν ν' : Measure (LeftQuotient (B.centralizer p))}
    (h : IsCompatible (B.centralizer p) μG μH ν) (h' : IsCompatible (B.centralizer p) μG μH' ν')
    (f : X → ℂ) :
    B.orbitalIntegral p ν' f = (haarScalarFactor μH' μH : ℂ)⁻¹ * B.orbitalIntegral p ν f := by
  rw [orbitalIntegral_haar_change B p hH h h' f, haarScalarFactor_self, NNReal.coe_one,
    Complex.ofReal_one, one_div]

/-- **Change of Haar measures in a character-weighted orbital integral** over the quotient by a
closed subgroup `H` of the centralizer: for orbit measures `m` (for `dg`) and `m'` (for `dg'`),
`orbital B p h m' ω f = (c(dg', dg) / c(m'.dh, m.dh)) * orbital B p h m ω f`. -/
theorem orbital_haar_change (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    [LocallyCompactSpace H] (h : H ≤ B.centralizer p) {dg dg' : Measure G} [dg.IsHaarMeasure]
    [dg'.IsHaarMeasure] (m : OrbitMeasure dg H) (m' : OrbitMeasure dg' H) (ω : G →* ℂˣ)
    (f : X → ℂ) :
    orbital B p h m' ω f =
      ((haarScalarFactor dg' dg : ℂ) / haarScalarFactor m'.dh m.dh) * orbital B p h m ω f :=
  m.compat.integral_haar_change m.closed m'.compat _

/-- **The orbital integral as a functional on the quotient line** `Mes G ⊗ Mes(H)^*`, read in
an orbit measure `m` for `dg`. By `orbitalLine_eq` it does not depend on `dg` or `m`. -/
def orbitalLine (B : TwistedSpace G X) (p : X) {H : Subgroup G} [LocallyCompactSpace H]
    (h : H ≤ B.centralizer p) {dg : Measure G} [dg.IsHaarMeasure] (m : OrbitMeasure dg H)
    (ω : G →* ℂˣ) (f : X → ℂ) : Module.Dual ℂ (QuotLine G H) :=
  quotIntegralOf dg m.dh m.ν (weightedOrbit B p h ω f)

omit [SecondCountableTopology G] in
/-- At the quotient vector of `(dg, m.dh)` the functional is the orbital integral for `m`. -/
@[simp] theorem orbitalLine_quotVec (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    [LocallyCompactSpace H] (h : H ≤ B.centralizer p) {dg : Measure G} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg H) (ω : G →* ℂˣ) (f : X → ℂ) :
    orbitalLine B p h m ω f (quotVec G H dg m.dh) = orbital B p h m ω f :=
  quotIntegralOf_quotVec _ _ _ _

/-- **Independence of the orbital functional** of the ambient and centralizer measures. -/
theorem orbitalLine_eq (B : TwistedSpace G X) (p : X) {H : Subgroup G} [LocallyCompactSpace H]
    (h : H ≤ B.centralizer p) {dg dg' : Measure G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
    (m : OrbitMeasure dg H) (m' : OrbitMeasure dg' H) (ω : G →* ℂˣ) (f : X → ℂ) :
    orbitalLine B p h m' ω f = orbitalLine B p h m ω f :=
  quotIntegralOf_eq m.closed m.compat m'.compat _

/-- The orbital functional read in `m` and evaluated at the quotient vector of another orbit
measure `m'` gives the orbital integral for `m'`. -/
theorem orbitalLine_quotVec_of (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    [LocallyCompactSpace H] (h : H ≤ B.centralizer p) {dg dg' : Measure G} [dg.IsHaarMeasure]
    [dg'.IsHaarMeasure] (m : OrbitMeasure dg H) (m' : OrbitMeasure dg' H) (ω : G →* ℂˣ)
    (f : X → ℂ) :
    orbitalLine B p h m ω f (quotVec G H dg' m'.dh) = orbital B p h m' ω f := by
  rw [← orbitalLine_eq B p h m m' ω f, orbitalLine_quotVec]

/-- **Coordinate cancellation for orbital integrals.** For every `x` in the quotient line,
the product of the orbital integral for an orbit measure with the quotient coordinate of its
Haar measures does not depend on the choice: the factor `c(dg', dg) / c(dh', dh)` of
`orbital_haar_change` cancels against the transition law of `quotCoord`. -/
theorem orbital_mul_quotCoord_eq (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    [LocallyCompactSpace H] (h : H ≤ B.centralizer p) {dg dg' : Measure G} [dg.IsHaarMeasure]
    [dg'.IsHaarMeasure] (m : OrbitMeasure dg H) (m' : OrbitMeasure dg' H) (ω : G →* ℂˣ)
    (f : X → ℂ) (x : QuotLine G H) :
    orbital B p h m' ω f * quotCoord G H dg' m'.dh x =
      orbital B p h m ω f * quotCoord G H dg m.dh x := by
  have := LinearMap.congr_fun (orbitalLine_eq B p h m m' ω f) x
  rwa [orbitalLine, orbitalLine, quotIntegralOf_apply, quotIntegralOf_apply] at this

end Orbital

/-! ## Comparison with `HaarFrame` -/

section Frame

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The `HaarFrame` of a Haar measure `μ`: the line `Mes G` with the coordinate of `μ`, in
which `μ` has coordinate one. -/
def haarFrame (μ : Measure G) [μ.IsHaarMeasure] : HaarFrame.{u} where
  Line := Mes G
  coord := coord G μ

variable {G}

@[simp] theorem haarFrame_coord_vec_self (μ : Measure G) [μ.IsHaarMeasure] :
    (haarFrame G μ).coord (vec G μ) = 1 :=
  coord_vec_self G μ

/-- Transition law between the frames of two Haar measures, on the common line `Mes G`. -/
theorem haarFrame_coord_eq_mul (μ' μ : Measure G) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (x : Mes G) :
    (haarFrame G μ).coord x = haarScalarFactor μ' μ * (haarFrame G μ').coord x :=
  coord_eq_mul G μ' μ x

/-- The linear isomorphism from the frame of `μ` to the Library's `measureFrame`
(`Line = ULift ℂ`), intertwining the coordinates. -/
def toMeasureFrame (μ : Measure G) [μ.IsHaarMeasure] :
    (haarFrame G μ).Line ≃ₗ[ℂ] measureFrame.{u}.Line :=
  (coord G μ).trans ULift.moduleEquiv.symm

@[simp] theorem measureFrame_coord_toMeasureFrame (μ : Measure G) [μ.IsHaarMeasure]
    (x : Mes G) : measureFrame.{u}.coord (toMeasureFrame μ x) = (haarFrame G μ).coord x :=
  rfl

/-- `μ` itself goes to the unit of `measureFrame`. -/
theorem measureFrame_coord_toMeasureFrame_vec (μ : Measure G) [μ.IsHaarMeasure] :
    measureFrame.{u}.coord (toMeasureFrame μ (vec G μ)) = 1 :=
  coord_vec_self G μ

/-- Under the identifications with `measureFrame`, the frames of `μ'` and `μ` differ by
`c(μ', μ)`. -/
theorem toMeasureFrame_eq_smul (μ' μ : Measure G) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (x : Mes G) :
    toMeasureFrame μ x = (haarScalarFactor μ' μ : ℂ) • toMeasureFrame μ' x := by
  apply (measureFrame.{u}).coord.injective
  rw [LinearEquiv.map_smul, measureFrame_coord_toMeasureFrame,
    measureFrame_coord_toMeasureFrame, haarFrame_coord_eq_mul μ' μ x, smul_eq_mul]

/-- **`Tests.withMeasure` is a test coordinate.** Let `A` be a family of tests whose
`HaarFrame` line is identified with `Mes G` by `e`, so that the frame coordinate is the
coordinate of a Haar measure `μ`. Then `A.withMeasure f y` is the pure tensor `[f] ⊗ e y` of
`A.Q ⊗ Mes G` read in the coordinate of `μ`. -/
theorem withMeasure_eq_testCoord (A : Tests.{u, w}) (μ : Measure G) [μ.IsHaarMeasure]
    (e : A.haar.Line ≃ₗ[ℂ] Mes G) (hA : ∀ y, A.haar.coord y = coord G μ (e y))
    (f : A.Test) (y : A.haar.Line) :
    A.withMeasure f y = testCoord G A.Q μ (A.classOf f ⊗ₜ e y) := by
  rw [testCoord_tmul, ← hA]
  rfl

/-- In such a frame, the test `f` with the Haar measure `μ'` is `c(μ', μ)` times its class. -/
theorem withMeasure_symm_vec (A : Tests.{u, w}) (μ' μ : Measure G) [μ.IsHaarMeasure]
    [μ'.IsHaarMeasure] (e : A.haar.Line ≃ₗ[ℂ] Mes G)
    (hA : ∀ y, A.haar.coord y = coord G μ (e y)) (f : A.Test) :
    A.withMeasure f (e.symm (vec G μ')) = (haarScalarFactor μ' μ : ℂ) • A.classOf f := by
  rw [Tests.withMeasure, hA, LinearEquiv.apply_symm_apply, coord_vec]

end Frame

end Langlands.HarmonicAnalysis.HaarLine
