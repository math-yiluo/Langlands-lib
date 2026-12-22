import Langlands.Stabilization.Geometric.Descent.SL2Pair.ShearOrbit
import Langlands.Stabilization.Geometric.Descent.IdentityDescent

/-! # The local descendant and the single shear term for the quarter turn -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

variable {H : GlobalKGroup ℚ} {j : H.Index} (e : model ℚ ≅ (H.component j).G)

/-- The centralizer embedding with source the chosen global component. -/
def shearEmbedding : (H.component j).G ⟶ group ℚ := e.inv ≫ modelι ℚ

theorem shearEmbedding_represents (hc : CentralizerStatement) :
    ((group ℚ).pointCentralizer (c ℚ)).IsRepresentedBy (shearEmbedding e) :=
  represents_precomp_iso hc.2.2.2.1 e.symm

variable (h : Hilbert90Statement.{0}) (hr : RestrictedProductStatement.{0})
    (S : Finset (Place ℚ)) (hj : JordanStatement.{0})
    (harch : ∀ w : InfinitePlace ℚ, Sum.inl w ∈ S) (hc : CentralizerStatement)

local notation "G₀" => globalGroup ℚ h hr

theorem shearEmbedding_apply :
    rationalPoints.map (shearEmbedding e) (shearOrbit ℚ h hr S hj harch e).x = u ℚ := by
  rw [shearOrbit_x, shearEmbedding, rationalPoints.map_apply, rationalPoints.map_apply,
    Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]
  exact modelι_shear ℚ

/-- The component of the descendant at the tuple of quarter turns. -/
def shearDescendant : LocalDescendant (TrivialQuotient.globalExtension (G₀))
    (j := (G₀).indices S ()) ((G₀).rationalAt S () (c ℚ)) (H.indices S j) :=
  TrivialQuotient.localDescendant (G := G₀) (H := H) (i := ()) (j := j) S (c ℚ)
    (shearEmbedding_represents e hc)

theorem shearDescendant_inclusion :
    (shearDescendant e h hr S hc).inclusion
      (H.rationalAt S j (shearOrbit ℚ h hr S hj harch e).x) = (G₀).rationalAt S () (u ℚ) := by
  unfold shearDescendant
  rw [TrivialQuotient.inclusion_rationalAt]
  exact congrArg ((G₀).rationalAt S ()) (shearEmbedding_apply e h hr S hj harch)

theorem shearDescendant_jordan :
    (G₀).rationalAt S () (c ℚ) * (shearDescendant e h hr S hc).inclusion
      (H.rationalAt S j (shearOrbit ℚ h hr S hj harch e).x) =
      (G₀).rationalAt S () (gamma ℚ) := by
  rw [shearDescendant_inclusion, ← map_mul, (hj ℚ).2.1]

variable {T : GeometricTests (TrivialQuotient.globalCharacter H) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter H) S T)

theorem shearIndex_mem_ΓunipAt :
    shearIndex ℚ h hr S hj harch e D ∈ D.ΓunipAt (H.indices S j) := by
  let a := shearOrbit ℚ h hr S hj harch e
  change (D.semisimple (D.orbital a.orbitalClass)).val = _
  rw [a.semisimple_orbital D]
  change (TrivialQuotient.globalTorus H).orbit _ (H.indices S j) (H.rationalAt S j 1) = _
  rw [map_one]

/-- The component-specific index in the inner sum. -/
def shearLabel : ↥(D.ΓunipAt (H.indices S j)) :=
  ⟨_, shearIndex_mem_ΓunipAt e h hr S hj harch D⟩

variable (ha : ConjugationCompatible ((shearDescendant e h hr S hc).testValues T)
      (D.invariantUnipAt (H.indices S j)))

/-- Contribution of the rational quarter turn with coefficient function `b`. -/
def shearTerm (b : D.Γ → ℂ) : ℂ :=
  invariantWeight (component ℚ).reductive S (splitLevels ℚ) (c ℚ) *
    (Nat.card (RationalComponents (component ℚ).reductive (c ℚ)) : ℂ)⁻¹ *
    (shearDescendant e h hr S hc).invariantOrbitSum ha b (shearLabel e h hr S hj harch D)

theorem shearTerm_eq (b : D.Γ → ℂ) :
    shearTerm e h hr S hj harch hc D ha b = b (shearIndex ℚ h hr S hj harch e D) := by
  unfold shearTerm shearDescendant
  rw [invariantWeight_c _ S hc, (hc.2.2.2.2.2 (component ℚ).reductive).2.2.2.1,
    Nat.cast_one, inv_one, one_mul, one_mul, TrivialQuotient.orbitSum]
  rfl

end Langlands.Stabilization.Geometric.Descent.SL2Pair
