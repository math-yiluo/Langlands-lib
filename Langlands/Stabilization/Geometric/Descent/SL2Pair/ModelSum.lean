import Langlands.Stabilization.Geometric.Descent.SL2Pair.RotationFibre
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelInduction

/-! # Evaluation of the rational descent sum at the quarter turn and shear -/

noncomputable section

universe v w r

open Langlands.Global
open scoped CategoryTheory.MonObj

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
local notation "q₀" => TrivialQuotient.globalExtension (globalGroup ℚ h hr)
local notation "γ₀" => D.orbital (RationalOrbit.orbitalClass (quarterTurnOrbit h hr S hj hS))
local notation "I₀" => RationalFibre (q₀) (D.semisimple (γ₀))
local notation "d₀" => quarterTurnFibre hc h hr S hj hS D
local notation "α₀" => modelIndex hc h hr S hj hS E

/-- Sum on the rational fibre with the rational component denominator.
The function `f` supplies the inner sum for each rational index. -/
def quarterTurnSum (f : (I₀) → ℂ) : ℂ :=
  ∑ᶠ d : I₀, invariantWeight (component ℚ).reductive S (splitLevels ℚ)
    (quarterTurnRep d.val.2) *
    (Nat.card (RationalComponents (component ℚ).reductive (quarterTurnRep d.val.2)) : ℂ)⁻¹ * f d

theorem quarterTurnSum_eq (f : (I₀) → ℂ) : quarterTurnSum h hr S hj hS D f = f (d₀) := by
  unfold quarterTurnSum
  simp_rw [mul_assoc]
  rw [quarterTurnFibre_finsum hc h hr S hj hS D]
  have he : quarterTurnRep (d₀).val.2 = c ℚ := quarterTurnRep_c hj
  rw [he, (hc.2.2.2.2.2 (component ℚ).reductive).2.2.2.1, Nat.cast_one, inv_one, one_mul]

variable {hc h hr S hj hS D E}
    (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues U)
      (E.invariantUnipAt ((modelGlobal hc h hr).indices S ())))
    (R : (modelSlice hc h hr S hj).GermTransport D E .ordinary)
    (hB : R.BasisOn ((modelSlice hc h hr S hj).ordinaryFamily D
      (D.orbital (quarterTurnOrbit h hr S hj hS).orbitalClass).1))
    (m : OrbitalRatios hc h hr S hj hS D E)

/-- At the rational quarter turn take the unipotent orbit selected by the
ordinary Jordan correspondence. -/
def modelInnerSum (b : E.Γ → ℂ) : ℂ :=
  (modelDescendant hc h hr S).invariantOrbitSum ha b
    ((modelLabelsEquiv ha R hB).symm (quarterTurnLabel hc h hr S hj hS D))

theorem modelInnerSum_eq (hn : m.Normalized R.ambient R.descendant m.scale) (b : E.Γ → ℂ) :
    modelInnerSum ha R hB b = b (α₀) := by
  unfold modelInnerSum
  rw [modelLabelsEquiv_preimage ha R hB m hn]
  exact (modelDescendant hc h hr S).invariantOrbitSum_of_connected ha
    (TrivialQuotient.connected_at (G := G₀) (H := H₀) (i := ()) (j := ()) S (c ℚ)
      (shearEmbedding_represents (modelGlobalIso hc h hr) hc)) b (modelLabel hc h hr S hj hS E)

theorem quarterTurnSum_shear (hn : m.Normalized R.ambient R.descendant m.scale)
    (f : (I₀) → ℂ) (b : E.Γ → ℂ) (hf : f (d₀) = modelInnerSum ha R hB b) :
    quarterTurnSum h hr S hj hS D f = b (α₀) := by
  rw [quarterTurnSum_eq hc, hf, modelInnerSum_eq ha R hB m hn]

theorem quarterTurnSum_comparison (hn : m.Normalized R.ambient R.descendant m.scale)
    (C : CoefficientFamilies.{0,v,w,r} E) {X : Set (EllipticCase.{0,v,w,r} ℚ)}
    (hX : modelCase hc h hr S E C ∈ X) (ih : InductionHypothesis (G₀) X)
    (f g : (I₀) → ℂ) (hf : f (d₀) = modelInnerSum ha R hB C.aEndEll)
    (hg : g (d₀) = modelInnerSum ha R hB C.aEll) :
    quarterTurnSum h hr S hj hS D f = quarterTurnSum h hr S hj hS D g := by
  rw [quarterTurnSum_shear ha R hB m hn f C.aEndEll hf,
    quarterTurnSum_shear ha R hB m hn g C.aEll hg]
  exact modelIndex_comparison hc h hr S E C hj hS hX ih

end Langlands.Stabilization.Geometric.Descent.SL2Pair
