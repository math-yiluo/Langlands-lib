import Langlands.Stabilization.Geometric.Descent.SL2Pair.IsolatedOrbits
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelMatching
import Langlands.Stabilization.Geometric.Descent.MeasureMatching
import Langlands.Stabilization.Geometric.Descent.RawSystem

/-! # Ordinary coefficient descent for the quarter turn before central projection -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v w r v' w' r'

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

attribute [local instance] GeometricTests.partTopology

variable {hc : CentralizerStatement} {h : Hilbert90Statement.{0}}
    {hr : RestrictedProductStatement.{0}} {S : Finset (Place ℚ)}
    {hj : JordanStatement.{0}} {hS : essentialPlaces ℚ ⊆ S}
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    {D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T}
    {E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U}
    {f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "p₀" => quarterTurnOrbit h hr S hj hS
local notation "q₀" => modelOrbit hc h hr S hj hS
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (p₀))
local notation "α₀" => modelIndex hc h hr S hj hS E
local notation "l₀" => modelLabel hc h hr S hj hS E

/-- A single instance of the ordinary raw formula (2.4), allowing another
representative of the local unipotent class and a change of measure by `z`. -/
def RawQuarterTurn (hS : essentialPlaces ℚ ⊆ S)
    (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary)
    (f : RawInvariant (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S)
    (a : RawInvariant (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S) : Prop :=
  ∃ (y : RationalOrbit (TrivialQuotient.globalCharacter (H₀)) S)
    (m : OrbitalLift.QuotientMeasure (quarterTurnOrbit h hr S hj hS).heightPoint)
    (n : OrbitalLift.QuotientMeasure y.heightPoint) (b d z : ℂˣ),
    y.s = 1 ∧ y.unipotentFactorClass = (modelOrbit hc h hr S hj hS).unipotentFactorClass ∧
    y.pair.Meets S modelLevels ∧ (quarterTurnOrbit h hr S hj hS).HasOrbitalRatio D m b ∧ y.HasOrbitalRatio E n d ∧
    R.MatchesMeasure (p := quarterTurnOrbit h hr S hj hS) (b := y) m n z ∧
    f (quarterTurnOrbit h hr S hj hS) m = invariantWeight (component ℚ).reductive S (splitLevels ℚ) (c ℚ) *
      (Nat.card ((quarterTurnOrbit h hr S hj hS).pair.stabilizer S) : ℂ)⁻¹ * (a y n / (z : ℂ))

namespace RawQuarterTurn

variable {R : (modelSlice hc h hr S hj).GermTransport D E .ordinary}
    {C : CoefficientFamilies.{0,v',w',r'} D} {A : CoefficientFamilies.{0,v,w,r} E}

theorem of_shear (m : OrbitalRatios hc h hr S hj hS D E) {z : ℂˣ}
    (hn : m.Normalized R.ambient R.descendant z)
    (ho : f (p₀) m.ambient = invariantWeight (component ℚ).reductive S (splitLevels ℚ) (c ℚ) *
      (Nat.card ((p₀).pair.stabilizer S) : ℂ)⁻¹ * (a (q₀) m.descendant / (z : ℂ))) :
    RawQuarterTurn hS R f a :=
  ⟨q₀, m.ambient, m.descendant, m.a, m.b, z, rfl, rfl,
    (modelOrbit_isolated hc h hr S hj hS).meets, m.ha, m.hb, hn, ho⟩

/-- Identify the coordinate picked out by the ordinary germs and evaluate
both projections. The scale in the raw formula is determined by the basis. -/
theorem identify (ho : RawQuarterTurn hS R f a)
    (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues U)
      (E.invariantUnipAt ((H₀).indices S ())))
    (hB : R.BasisOn ((modelSlice hc h hr S hj).ordinaryFamily D (γ₀).1))
    (hp : f.Projection (q := TrivialQuotient.globalExtension (G₀)) C (γ₀) (fun _ => splitLevels ℚ))
    (hu : UnipotentSeries.RawSource A (fun _ => modelLevels) a) :
    D.invariant (γ₀) = R.ordinary (l₀) ∧ C.aEll (γ₀) = A.aEll (α₀) := by
  obtain ⟨y, m, n, b, d, z, hy, hclass, hmeet, hm, hn, hz, he⟩ := ho
  have hα := modelIndex_mem_ΓellUnip hc h hr S hj hS E
  have heq : E.orbital y.orbitalClass = (α₀) :=
    ((unipotentClass E (fun _ => modelLevels) hu.good y (y.mem_Γunip_of_one E hy)).2.2.2.2.2.2.1
      (q₀) hα.2).mpr hclass
  obtain ⟨hlabel, hscale⟩ := (R.matchesMeasure_iff hm hn
    (show E.orbital y.orbitalClass = (l₀).val from heq) ha hB z).mp hz
  refine ⟨hlabel, ?_⟩
  have hyproj : a.Projection (q := TrivialQuotient.globalExtension (H₀)) A
      (E.orbital y.orbitalClass) (fun _ => modelLevels) := by
    rw [heq]
    exact hu.projection_of_unipotent hα.1 hα.2 (modelIndex_admissible hc h hr S hj hS E)
  have hyiso : TrivialQuotient.Isolated (fun _ => modelLevels) y :=
    .of_one ⟨_, hS (infinite_mem_essentialPlaces ℚ Rat.infinitePlace)⟩ hy hmeet
  refine ((quarterTurn_isolated hc h hr S hj hS).coefficient hp hm).trans
    (Eq.trans ?_ ((hyiso.coefficient hyproj hn).symm.trans (congrArg A.aEll heq)))
  rw [he,
    invariantWeight_c (component ℚ).reductive S hc, quarterTurn_stabilizer_card hc h hr S hj hS,
    Nat.cast_one, inv_one, one_mul, one_mul, hscale, Units.val_mul, ← mul_assoc,
    div_mul_cancel₀ _ z.ne_zero]

end RawQuarterTurn
end Langlands.Stabilization.Geometric.Descent.SL2Pair
