import Langlands.Endoscopy.SimultaneousTransfer.InversionDensity
import Langlands.Endoscopy.SimultaneousTransfer.InversionRegular
import Langlands.Endoscopy.SimultaneousTransfer.InversionMeasures
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer
open MeasureTheory HarmonicAnalysis QuotientIntegration Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000

namespace OrbitMeasure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  {H : Subgroup G} (h : H = ⊥)

/-- Transport the mass-one normalization to a subgroup proved trivial. -/
def ofTrivial (h : H = ⊥) : OrbitMeasure dg H := h.symm ▸ trivial dg

def ofTrivialComponents {Z : Subgroup G} [Finite Z] (le : H ≤ Z) :
    Components le (ofTrivial dg h) (counting dg Z) := by
  subst H
  exact trivialComponents dg Z

theorem ofTrivial_orbital (B : TwistedSpace G G) (p : G) (le : H ≤ B.centralizer p)
    (f : G → ℂ) :
    (Integrable (weightedOrbit B p le 1 f) (ofTrivial dg h).ν ↔
      Integrable (fun x => f (B.conj x p)) dg) ∧
    orbital B p le (ofTrivial dg h) 1 f = ∫ x, f (B.conj x p) ∂dg := by
  subst H
  change (Integrable _ (trivialQuotientMeasure dg) ↔ _) ∧
    (∫ q, weightedOrbit B p le 1 f q ∂trivialQuotientMeasure dg) = _
  rw [integral_trivialQuotientMeasure]
  constructor
  · refine (integrable_map_equiv trivialQuotientHomeomorph.symm.toMeasurableEquiv
      (weightedOrbit B p le 1 f)).trans ?_
    change Integrable (fun x => weightedOrbit B p le 1 f (Quotient.mk _ x)) dg ↔ _
    simp [weightedOrbit, descend_mk]
  · simp [weightedOrbit, descend_mk]

end OrbitMeasure

namespace Inversion
variable {F : Type} [Field F] [CharZero F]

/-- Every rational point carries a regular model. -/
def regularPoint (p : rationalPoints (torus F)) : Regular (twist F) := ⟨p, ⟨regularModel p⟩⟩

private theorem finiteStabilizer (p : rationalPoints (torus F)) :
    Finite ((rationalTwist (twist F)).centralizer p) :=
  Nat.finite_of_card_ne_zero (by rw [rational_centralizer_card]; decide)

attribute [local instance] finiteStabilizer

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ] (dg : Measure Fˣ) [dg.IsHaarMeasure]

/-- Source in the rational chart of the algebraic inversion twist. -/
def rationalSource : Source (twist F) where
  reductive := isSplitTorus_gm.isConnectedReductive
  finiteOrder := finiteOrder F
  ω := 1
  continuous := continuous_const
  dg := rationalHaar dg
  model p := regularModel p.val
  le _ := (neutral_eq_bot F).le.trans bot_le
  neutral _ := OrbitMeasure.ofTrivial (rationalHaar dg) (neutral_eq_bot F)
  full p := OrbitMeasure.counting (rationalHaar dg) ((rationalTwist (twist F)).centralizer p.val)
  components _ := OrbitMeasure.ofTrivialComponents (rationalHaar dg) (neutral_eq_bot F) _

theorem converges : (rationalSource dg).Converges := by
  intro p f
  exact (OrbitMeasure.ofTrivial_orbital (rationalHaar dg) (neutral_eq_bot F)
    (rationalTwist (twist F)) p.val ((rationalSource dg).le p) f).1.mpr
    (rational_integrable dg p.val f)

theorem normalized_eq (p : Regular (twist F)) (f : SchwartzBruhat (rationalPoints (torus F))) :
    (rationalSource dg).normalized (converges dg) p f = orbital dg (scalar p.val) (scalarTests f) := by
  change sqrtDiscriminant (twist F) p.val * SimultaneousTransfer.orbital (rationalTwist (twist F))
    p.val ((rationalSource dg).le p) (OrbitMeasure.ofTrivial (rationalHaar dg) (neutral_eq_bot F))
      1 f = _
  rw [(OrbitMeasure.ofTrivial_orbital (rationalHaar dg) (neutral_eq_bot F)
    (rationalTwist (twist F)) p.val ((rationalSource dg).le p) f).2]
  exact rational_integral dg p.val f

theorem index_eq (p : Regular (twist F)) :
    (rationalSource dg).index p = 2 := by
  change componentIndex (neutralPoints (signsInclusion F)) _ = 2
  rw [neutral_eq_bot, OrbitMeasure.index_trivial, rational_centralizer_card]

theorem coherent : (rationalSource dg).Coherent := by
  intro p q g _
  refine ⟨ContinuousMulEquiv.refl (neutralPoints (signsInclusion F)), ?_, ?_⟩
  · intro a
    change a.val = g⁻¹ * a.val * g
    rw [mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · exact MeasurePreserving.id _

theorem fullIntegral_eq (p : Regular (twist F)) (f : SchwartzBruhat (rationalPoints (torus F))) :
    (rationalSource dg).fullIntegral p f = fullOrbital dg (scalar p.val) (scalarTests f) := by
  rw [← Source.inv_index_mul_normalized _ centralizerIndex (converges dg),
    index_eq, normalized_eq, full_eq, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]

end Inversion
end Langlands.Endoscopy.SimultaneousTransfer
