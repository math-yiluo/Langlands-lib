import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelSlice
import Langlands.Stabilization.Geometric.Descent.SL2Pair.OrbitalRatios
import Langlands.Stabilization.Geometric.Descent.GermTransport

/-! # Regular germ matching for the quarter turn and the shear -/

noncomputable section

open Langlands.Global Filter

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

/-- The unipotent coordinate of the shear on the localized model component. -/
def modelLabel : ↥(E.ΓunipAt ((modelGlobal hc h hr).indices S ())) :=
  shearLabel (modelGlobalIso hc h hr) h hr S hj
    (fun w => hS (infinite_mem_essentialPlaces ℚ w)) E

theorem modelLabel_val : (modelLabel hc h hr S hj hS E).val = modelIndex hc h hr S hj hS E := rfl

namespace OrbitalRatios

variable {hc h hr S hj hS D E} (m : OrbitalRatios hc h hr S hj hS D E)

local notation "J₀" => modelSlice hc h hr S hj
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "α₀" => modelLabel hc h hr S hj hS E

/-- Matching of normalized ordinary orbital integrals on the simultaneous
regular locus near one implies the indicated comparison at the two singular lifts. -/
def Normalized (N : D.RegularNormalization) (M : E.RegularNormalization) (z : ℂˣ) : Prop :=
  ∀ (f : T.space) (t : U.space),
    (∀ᶠ a in (J₀).atOne, a.ambient.integral N .ordinary f * (a.descendant.ratio M : ℂ) =
      a.descendant.integral M .ordinary t * (a.ambient.ratio N : ℂ)) →
    OrbitalLift.value m.ambient f = (z : ℂ) * OrbitalLift.value m.descendant t

variable (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary)

theorem ordinary_eval {f : T.space} {t : U.space}
    (he : (J₀).ambientGerm D .ordinary f = (J₀).descendantGerm E .ordinary t) :
    R.ordinary (α₀) f = E.invariant (modelIndex hc h hr S hj hS E) t := by
  unfold JordanSlice.GermTransport.ordinary
  rw [R.transport_eval _ he, modelLabel_val]

theorem normalized_iff : m.Normalized R.ambient R.descendant m.scale ↔
    D.invariant (γ₀) = R.ordinary (α₀) := by
  constructor
  · intro hn
    apply LinearMap.ext
    intro f
    obtain ⟨t, ht⟩ := R.exists_test f
    refine Eq.trans ?_ (ordinary_eval (hS := hS) R ht).symm
    exact (m.value_eq_iff f t).mp (hn f t (((J₀).germ_eq_iff_integral .ordinary
      R.ambient R.descendant f t).mp ht))
  · intro he f t ht
    apply (m.value_eq_iff f t).mpr
    rw [he]
    exact ordinary_eval R (((J₀).germ_eq_iff_integral .ordinary R.ambient R.descendant f t).mpr ht)

theorem normalized_unique {z w : ℂˣ} (hz : m.Normalized R.ambient R.descendant z)
    (hw : m.Normalized R.ambient R.descendant w) : z = w := by
  obtain ⟨f, hf⟩ : ∃ f, D.invariant (γ₀) f ≠ 0 := by
    by_contra! he
    exact D.invariant_ne_zero (γ₀) (LinearMap.ext he)
  obtain ⟨t, ht⟩ := R.exists_test f
  have hreg := ((J₀).germ_eq_iff_integral .ordinary R.ambient R.descendant f t).mp ht
  have hne : OrbitalLift.value m.descendant t ≠ 0 := by
    intro hzero
    have ha := hz f t hreg
    rw [m.ambient_value, hzero, mul_zero] at ha
    exact mul_ne_zero m.a.ne_zero hf ha
  exact Units.ext (mul_right_cancel₀ hne ((hz f t hreg).symm.trans (hw f t hreg)))

end OrbitalRatios
end Langlands.Stabilization.Geometric.Descent.SL2Pair
