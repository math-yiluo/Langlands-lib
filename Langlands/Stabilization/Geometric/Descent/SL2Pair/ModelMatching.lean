import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelSum
import Langlands.Stabilization.Geometric.Descent.RationalOrbitSum

/-! # Recognizing the shear by matching tests -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

variable {hc : CentralizerStatement} {h : Hilbert90Statement.{0}}
    {hr : RestrictedProductStatement.{0}} {S : Finset (Place ℚ)}
    {hj : JordanStatement.{0}} {hS : essentialPlaces ℚ ⊆ S}
    {T : GeometricTests (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S}
    {U : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    {D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T}
    {E : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S U}
    (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues U)
      (E.invariantUnipAt ((modelGlobal hc h hr).indices S ())))
    (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary)
    (m : OrbitalRatios hc h hr S hj hS D E)

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "J₀" => modelSlice hc h hr S hj
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "I₀" => RationalFibre (q₀) (D.semisimple (γ₀))
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D
local notation "L₀" => modelDescendant hc h hr S
local notation "α₀" => modelLabel hc h hr S hj hS E

/-- The unipotent label must evaluate on matched tests to the given
ambient orbital coordinate, with the rational component average. -/
def MatchesQuarterTurn (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)
    (D : DistributionBasis (TrivialQuotient.globalCharacter (globalGroup ℚ h hr)) S T)
    (a : ↥(E.ΓunipAt ((H₀).indices S ()))) : Prop :=
  AgreesOn ((modelSlice hc h hr S hj).Matches D E .ordinary)
    (D.invariant (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass))
    ((L₀).invariantAverage ha a)

theorem matchesQuarterTurn_iff (hn : m.Normalized R.ambient R.descendant m.scale)
    (a : ↥(E.ΓunipAt ((H₀).indices S ()))) :
    MatchesQuarterTurn ha hj hS D a ↔ a = (α₀) := by
  unfold MatchesQuarterTurn
  rw [(m.normalized_iff R).mp hn]
  constructor
  · intro hm
    have he := (R.ordinary_agrees ha a).unique_ambient hm R.descend
    have ho := (R.ordinary_eq_iff ha a (α₀)).mp he
    rwa [model_invariantOrbit ha, Set.mem_singleton_iff] at ho
  · rintro rfl
    exact R.ordinary_agrees ha _

theorem modelNormalizedOrbit_eq (hn : m.Normalized R.ambient R.descendant m.scale)
    (a : ↥(E.ΓunipAt ((H₀).indices S ()))) (hm : MatchesQuarterTurn ha hj hS D a)
    (b : E.Γ → ℂ) :
    (L₀).normalizedRationalOrbit () (c ℚ) ha b a = b (modelIndex hc h hr S hj hS E) := by
  rw [(matchesQuarterTurn_iff ha R m hn a).mp hm]
  change (Nat.card (RationalComponents (component ℚ).reductive (c ℚ)) : ℂ)⁻¹ *
    (L₀).invariantOrbitSum ha b (α₀) = _
  rw [(hc.2.2.2.2.2 (component ℚ).reductive).2.2.2.1, Nat.cast_one, inv_one, one_mul]
  exact (L₀).invariantOrbitSum_of_connected ha
    (TrivialQuotient.connected_at (G := G₀) (H := H₀) (i := ()) (j := ()) S (c ℚ)
      (shearEmbedding_represents (modelGlobalIso hc h hr) hc)) b (α₀)

theorem quarterTurnFibre_apply (hn : m.Normalized R.ambient R.descendant m.scale)
    (a : ↥(E.ΓunipAt ((H₀).indices S ()))) (hm : MatchesQuarterTurn ha hj hS D a)
    (b : E.Γ → ℂ) (f : (I₀) → ℂ)
    (hf : f (d₀) = (L₀).normalizedRationalOrbit () (c ℚ) ha b a) :
    (∑ᶠ d : I₀, invariantWeight (component ℚ).reductive S (splitLevels ℚ)
      (quarterTurnRep d.val.2) * f d) = b (modelIndex hc h hr S hj hS E) := by
  rw [quarterTurnFibre_finsum hc h hr S hj hS D, hf, modelNormalizedOrbit_eq ha R m hn a hm]

end Langlands.Stabilization.Geometric.Descent.SL2Pair
