import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelOrbit
import Langlands.Stabilization.Geometric.OrbitalLift

/-! # Orbital measures at the rational pair and the centralizer shear -/

noncomputable section

open Langlands.Global

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

attribute [local instance] GeometricTests.partTopology

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U)

local notation "p₀" => quarterTurnOrbit h hr S hj hS
local notation "q₀" => modelOrbit hc h hr S hj hS

/-- Ordinary quotient measures on the two actual rational lifts, together
with the two lift-to-basis ratios in the convention of STF I (1.4). -/
structure OrbitalRatios where
  ambient : OrbitalLift.QuotientMeasure (p₀).heightPoint
  descendant : OrbitalLift.QuotientMeasure (q₀).heightPoint
  a : ℂˣ
  b : ℂˣ
  ha : (p₀).HasOrbitalRatio D ambient a
  hb : (q₀).HasOrbitalRatio E descendant b

namespace OrbitalRatios

variable {hc h hr S hj hS D E} (m : OrbitalRatios hc h hr S hj hS D E)

local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "α₀" => modelIndex hc h hr S hj hS E

/-- The quotient of the two ratios, oriented from the descendant
integral to the ambient integral. -/
def scale : ℂˣ := m.a / m.b

theorem scale_eq (n : OrbitalRatios hc h hr S hj hS D E)
    (ha : m.ambient = n.ambient) (hb : m.descendant = n.descendant) : m.scale = n.scale := by
  have ea : m.a = n.a := m.ha.unique (ha.symm ▸ n.ha)
  have eb : m.b = n.b := m.hb.unique (hb.symm ▸ n.hb)
  rw [scale, scale, ea, eb]

theorem ambient_value (f : T.space) :
    OrbitalLift.value m.ambient f = (m.a : ℂ) * D.invariant (γ₀) f := m.ha.value_eq f

theorem descendant_value (t : U.space) :
    OrbitalLift.value m.descendant t = (m.b : ℂ) * E.invariant (α₀) t := m.hb.value_eq t

/-- Relate matching in basis coordinates to matching the ordinary integrals.
No condition equating the two quotient measures is imposed. -/
theorem value_eq_iff (f : T.space) (t : U.space) :
    OrbitalLift.value m.ambient f = (m.scale : ℂ) * OrbitalLift.value m.descendant t ↔
      D.invariant (γ₀) f = E.invariant (α₀) t := by
  rw [m.ambient_value, m.descendant_value, ← mul_assoc, ← Units.val_mul, scale, div_mul_cancel]
  exact ⟨mul_left_cancel₀ (Units.ne_zero m.a), congrArg ((m.a : ℂ) * ·)⟩

theorem ambient_vanishes (f : T.space)
    (hf : Disjoint (T.support f) (quarterTurnOrbit h hr S hj hS).orbitalClass.val) :
    OrbitalLift.value m.ambient f = 0 := by
  rw [m.ambient_value, (quarterTurnOrbit h hr S hj hS).vanishes_off_orbit D f hf, mul_zero]

theorem descendant_vanishes (t : U.space)
    (ht : Disjoint (U.support t) (modelOrbit hc h hr S hj hS).orbitalClass.val) :
    OrbitalLift.value m.descendant t = 0 := by
  rw [m.descendant_value, modelIndex,
    (modelOrbit hc h hr S hj hS).vanishes_off_orbit E t ht, mul_zero]

theorem scale_unique {z : ℂˣ} (f : T.space) (t : U.space)
    (ht : E.invariant (α₀) t ≠ 0) (he : D.invariant (γ₀) f = E.invariant (α₀) t)
    (hz : OrbitalLift.value m.ambient f = (z : ℂ) * OrbitalLift.value m.descendant t) :
    z = m.scale := by
  have hn : OrbitalLift.value m.descendant t ≠ 0 := by
    rw [m.descendant_value]
    exact mul_ne_zero (Units.ne_zero _) ht
  exact Units.ext (mul_right_cancel₀ hn (hz.symm.trans ((m.value_eq_iff f t).mpr he)))

end OrbitalRatios
end Langlands.Stabilization.Geometric.Descent.SL2Pair
