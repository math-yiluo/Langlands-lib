import Langlands.Stabilization.Descent.DescentCover
import Langlands.Stabilization.Descent.DescentConjugacy

/-! # Rational multiplicities in the last sum of MW VII.8.4 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Field Global StableParameters Endoscopy.TwistedConjugacy Filter
open scoped Classical CategoryTheory.MonObj

universe u v w

namespace DescentFinal

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P : DescentPlaces F} [MulDistribMulAction (absoluteGaloisGroup F) P.G]
  {R : Finset P.D.Y} {Y : DescentAssembly.Family P V R}
  (Z : DescentAssembly.Family.Cover Y) {A : GeometricCoefficients.Input F V} (D : A.Parameters)

/-- The class represented by the normalized pair in the original coordinates. -/
def parameter (e : Z.C = D.source) : D.Param :=
  cast (congrArg Stab e) Z.p.classOf

/-- Condition (2) at all places away from `V`. -/
def MeetsLevels (C : A.GlobalClass) : Prop :=
  ∃ a : A.Point, a ∈ C.val ∧ A.IntegralOutside a

/-- Fibres of the class map on the full rational descent set, the class of
each selected representative and the inclusions at those representatives.
The fibres can all be empty even though the ambient `P.D.Y` contains one. -/
structure Rational where
  fibre : A.GlobalClass → Set P.D.Y
  label : R → A.GlobalClass
  chart : ∀ d : R, DescentConjugacy.Chart Z.chambers Z.p P.D d.val
  i : ∀ d, (Y.m d).I →* fixedGroup (absoluteGaloisGroup F) (chart d).C.Z

namespace Rational

variable {Z} (L : Rational Z (A := A))

/-- The numerical formula of VI.2.3(7), using the index in the full
rational centralizer. -/
def Formula (f : A.ordinary.Q) (W : Finset (Place F)) (d : R) : Prop :=
  D.coeff (L.label d) f = (((Y.m d).G.map (L.i d)).index : ℂ)⁻¹ *
    (Y.ω (Y.b W d) : ℂ) * Z.unipotent d (Z.f d)

end Rational
end DescentFinal

open DescentFinal

/-- Passage from the normalized rational sum in VII.8.3(1) to the invariant
distribution in VII.1.9, including the case of an empty rational fibre. -/
def DescentFinalStatement : Prop :=
  DescentComponentsStatement → DescentFixedStatement → DescentConjugacyStatement →
  ∀ {F : Type} [Field F] [NumberField F] {P : DescentPlaces F}
    [MulDistribMulAction (absoluteGaloisGroup F) P.G] {V : Finset (Place F)}
    [Fintype (P.Profile V)] {R : Finset P.D.Y} (Y : DescentAssembly.Family.{u,v} P V R)
    (Z : DescentAssembly.Family.Cover.{w,u,v} Y)
    {A : GeometricCoefficients.Input F V} (D : A.Parameters) (e : Z.C = D.source)
    (f : A.ordinary.Q) (L : Rational Z (A := A)),
    (parameter Z D e ∈ Set.range D.chi → P.Represents V R) →
    (∀ d : R, ∀ C, d.val ∈ L.fibre C ↔ L.label d = C) →
    (∀ C y z, y ∈ L.fibre C → P.D.doubleClass y = P.D.doubleClass z → z ∈ L.fibre C) →
    (∀ C, (L.fibre C).Nonempty ↔ D.label C = parameter Z D e) →
    (∀ C, ∀ y ∈ L.fibre C, y ∈ P.outside V ↔ MeetsLevels C) →
    (∀ C, D.label C = parameter Z D e → D.coeff C ≠ 0 → MeetsLevels C) →
    (∀ d z, z ∈ L.fibre (L.label d) ↔ (L.chart d).Conjugate z) →
    (∀ d, Function.Injective (L.i d) ∧ (L.i d).range =
      (L.chart d).E.j.range.comap ((L.chart d).C.i.comp
        (fixedGroup (absoluteGaloisGroup F) (L.chart d).C.Z).subtype)) →
    (∀ d, ∀ᶠ W in atTop, L.Formula D f W d) →
    D.invariant (parameter Z D e) = ∑ C ∈ Finset.univ.image L.label, D.coeff C ∧
    (parameter Z D e ∉ Set.range D.chi → IsEmpty ↥R ∧ D.invariant (parameter Z D e) = 0) ∧
    (∀ᶠ W in atTop,
      (∀ d, Z.contribution W d = ((L.chart d).C.rationalIndex : ℂ) * D.coeff (L.label d) f) ∧
      (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹ * ∑ d, Z.contribution W d =
        D.invariant (parameter Z D e) f) ∧
    ((∀ᶠ W in atTop,
      (Nat.card Z.Weyl : ℂ)⁻¹ * (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹ * (∑ h, Y.localSum h) =
        (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹ * ∑ d, Z.contribution W d) →
      (Nat.card Z.Weyl : ℂ)⁻¹ * (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹ * (∑ h, Y.localSum h) =
        D.invariant (parameter Z D e) f)

end Langlands.Stabilization.Descent
