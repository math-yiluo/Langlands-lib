import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelGerms
import Langlands.Stabilization.Geometric.Descent.JordanLabels
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple

/-! # Jordan labels on the quarter-turn slice -/

noncomputable section

open Langlands.Global

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U)

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "J₀" => modelSlice hc h hr S hj
local notation "d₀" => modelDescendant hc h hr S
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "α₀" => modelLabel hc h hr S hj hS E

/-- The ordinary label of the pair in its block on the semisimple slice. -/
def quarterTurnLabel : ↥((J₀).OrdinaryLabels D (γ₀).1) := by
  refine ⟨(γ₀).2, ?_⟩
  change (D.semisimple (γ₀)).val = _
  rw [(quarterTurnOrbit h hr S hj hS).semisimple_orbital D]
  rfl

theorem quarterTurnLabel_form :
    (J₀).ordinaryFamily D (γ₀).1 (quarterTurnLabel hc h hr S hj hS D) = D.invariant (γ₀) := rfl

/-- The rational quarter turn belongs to the outer indexing fibre. -/
def quarterTurnFibre : RationalFibre (q₀) (D.semisimple (γ₀)) := by
  refine ⟨⟨(), RationalSS.ofPoint (c ℚ) (gamma_jordan ℚ hj).1⟩, ?_⟩
  exact ((J₀).ordinary_quotientClass D (γ₀).1 (quarterTurnLabel hc h hr S hj hS D)).symm

variable {hc h hr S hj hS D E}
    (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues U)
      (E.invariantUnipAt ((modelGlobal hc h hr).indices S ())))

include ha in
theorem model_invariantOrbit (a : ↥(E.ΓunipAt ((H₀).indices S ()))) :
    (d₀).invariantOrbit E a = {a} :=
  (d₀).invariantOrbit_of_connected ha
    (TrivialQuotient.connected_at (G := G₀) (H := H₀) (i := ()) (j := ()) S (c ℚ)
      (shearEmbedding_represents (modelGlobalIso hc h hr) hc)) a

theorem model_invariantAverage (a : ↥(E.ΓunipAt ((H₀).indices S ()))) :
    (d₀).invariantAverage ha a = E.invariant a.val := by
  have he : ((d₀).invariantOrbit_finite ha a).toFinset = {a} := by
    ext b
    simp [model_invariantOrbit ha a]
  simp only [LocalDescendant.invariantAverage, LocalDescendant.invariantOrbitForm, he,
    Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]
  rfl

variable (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary)
    (hB : R.BasisOn ((modelSlice hc h hr S hj).ordinaryFamily D
      (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass).1))

/-- On this slice the component action has singleton orbits, giving labels
indexed by the unipotent coordinates themselves. -/
def modelLabelsEquiv : ↥(E.ΓunipAt ((H₀).indices S ())) ≃ ↥((J₀).OrdinaryLabels D (γ₀).1) :=
  (Equiv.ofInjective ((d₀).invariantOrbit E) (by
    intro a b he
    rw [model_invariantOrbit ha a, model_invariantOrbit ha b] at he
    exact Set.singleton_injective he)).trans (R.ordinaryLabelsEquiv ha hB)

theorem modelLabelsEquiv_form (a : ↥(E.ΓunipAt ((H₀).indices S ()))) :
    (J₀).ordinaryFamily D (γ₀).1 (modelLabelsEquiv ha R hB a) = R.ordinary a :=
  R.ordinaryLabelsEquiv_apply ha hB a

theorem modelLabelsEquiv_agrees (a : ↥(E.ΓunipAt ((H₀).indices S ()))) :
    AgreesOn ((J₀).Matches D E .ordinary)
      ((J₀).ordinaryFamily D (γ₀).1 (modelLabelsEquiv ha R hB a)) (E.invariant a.val) := by
  rw [modelLabelsEquiv_form, ← model_invariantAverage ha a]
  exact R.ordinary_agrees ha a

variable (m : OrbitalRatios hc h hr S hj hS D E)

theorem modelLabelsEquiv_shear_iff :
    modelLabelsEquiv ha R hB (α₀) = quarterTurnLabel hc h hr S hj hS D ↔
      m.Normalized R.ambient R.descendant m.scale := by
  rw [← ((J₀).independent_ordinaryFamily D (γ₀).1).injective.eq_iff,
    modelLabelsEquiv_form, quarterTurnLabel_form, m.normalized_iff R, eq_comm]

theorem modelLabelsEquiv_preimage (hn : m.Normalized R.ambient R.descendant m.scale) :
    (modelLabelsEquiv ha R hB).symm (quarterTurnLabel hc h hr S hj hS D) = (α₀) :=
  (modelLabelsEquiv ha R hB).symm_apply_eq.mpr ((modelLabelsEquiv_shear_iff ha R hB m).mpr hn).symm

end Langlands.Stabilization.Geometric.Descent.SL2Pair
