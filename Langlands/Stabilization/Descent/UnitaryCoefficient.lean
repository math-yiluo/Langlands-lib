import Langlands.Stabilization.Descent.UnitaryAction
import Langlands.Stabilization.Descent.UnitaryDescent
import Langlands.Stabilization.Descent.ParameterClasses
import Langlands.Stabilization.Descent.ParameterLocalization

/-! # The rational identity in the unitary class distribution -/

noncomputable section
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.Descent

open Global TwistedElliptic PrenormParameters StableParameters GeometricCoefficients

namespace UnitaryOrbit

variable {C : Chart} {F : Diagonal C} {M : Model F.A C.D}
  {B : PrenormParameters.Comparison M} {V : Finset (Place ℚ)} {A : Input ℚ V}

/-- The coefficient family uses the same twisted space, parameter coordinates
and stable class map at every rational semisimple point. -/
structure Alignment (J : ClassComparison C.hG B) (D : A.Parameters) : Prop where
  same : space C.hG C.θ = A.X.space
  source : M.coords = D.source
  chi : ∀ a : (space C.hG C.θ).Point,
    D.chi (orbitClass (cast (congrArg StableCorrespondence.Space.Point same) a)) =
      cast (congrArg Stab source) (J.chiDesc (orbitClass a))

namespace Alignment

variable {J : ClassComparison C.hG B} {D : A.Parameters} (T : Alignment J D)

/-- Transport the actual rational point before taking its ordinary orbit. -/
def ordinary (r : MW.Semisimple C.θ) : A.GlobalClass :=
  let a : A.Point := cast (congrArg StableCorrespondence.Space.Point T.same) (J.point r)
  ⟨A.globalOrbit a, Set.mem_range_self a⟩

/-- Parameter of the positive readout in the coefficient family's coordinates. -/
def parameter (p : MW.Parameter F.A C.D) : D.Param :=
  cast (congrArg Stab T.source) (B.pair p.val).classOf

/-- The rational fibre of the endpoint map in VII.8.4. -/
def fibre (O : A.GlobalClass) : Set C.inclusion.Y :=
  {y | ∃ r : MW.Semisimple C.θ, endpoint C.θ 1 y.val = geometricPoint r.val ∧ T.ordinary r = O}

/-- The rest of the VII.1.9 sum, excluding only the rational identity class. -/
def others (p : MW.Parameter F.A C.D) : Set A.GlobalClass :=
  {O | D.label O = T.parameter p ∧ O ≠ T.ordinary (unitaryPoint C)}

end Alignment
end UnitaryOrbit

open UnitaryOrbit

/-- Identify the global rational fibre for every class and separate the
identity summand in the invariant distribution of the actual parameter. -/
def UnitaryCoefficientStatement : Prop :=
  ∀ (C : Chart) (F : Diagonal C) (x : Geom C.L.group) (p : MW.Parameter F.A C.D),
    C.m x = g C.a → F.realizes x p →
    ∀ (M : Model F.A C.D) (B : PrenormParameters.Comparison M) (J : ClassComparison C.hG B)
      (V : Finset (Place ℚ)) (A : Input ℚ V) (D : A.Parameters) (T : Alignment J D),
      let O₁ := T.ordinary (unitaryPoint C)
      let X := T.parameter p
      D.label O₁ = X ∧
      (∀ y : C.inclusion.Y, ∃! O, y ∈ T.fibre O) ∧
      (∀ O, (T.fibre O).Nonempty ↔ D.label O = X) ∧
      (∀ y : C.inclusion.Y, y ∈ T.fibre O₁ ↔ C.returns y.val) ∧
      (D.RationalLocalization →
        SumsOn {O | D.label O = X} D.coeff (D.invariant X) ∧
        D.invariant X = D.coeff O₁ + ∑ᶠ O ∈ T.others p, D.coeff O ∧
        A.coeff (D.atV O₁) = D.coeff O₁ +
          ∑ᶠ O ∈ {O | D.atV O = D.atV O₁ ∧ O ≠ O₁}, D.coeff O)

end Langlands.Stabilization.Descent
