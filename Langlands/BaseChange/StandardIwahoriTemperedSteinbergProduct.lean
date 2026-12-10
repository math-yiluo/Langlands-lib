import Langlands.BaseChange.StandardIwahoriSquareIntegrableSteinberg
import Langlands.Representation.Classification.TemperedBlockExhaustionProof

/-! # Tempered representations with standard Iwahori fixed vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet Classification GeneralLinear Unramified _root_.CategoryTheory

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

/-- The centered Steinberg in positive rank twisted by the determinant
character with uniformizer value `z`. -/
def unramifiedSteinbergFactor (z : ℂˣ) :
    (n : ℕ) → 0 < n → SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)
  | 0, hn => (Nat.not_lt_zero 0 hn).elim
  | d + 1, _ => (CyclicCenteredSteinberg.steinberg.{u,v} F d).twist
      ((T).determinantUnramifiedCharacter (d + 1) z)
      ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) z)

private theorem squareIntegrable_equiv_factor {n : ℕ} (hn : 0 < n)
    (A : SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier))
    (hi : A.representation.IsIrreducible) (hsi : (T).IsSquareIntegrable A.representation)
    (hfix : fixedVectors A.representation (J0 F.Carrier (Fin.val : Fin n → ℕ)) ≠ ⊥) :
    ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ Nonempty (A ≅ unramifiedSteinbergFactor.{u,v} F z n hn) := by
  cases n with
  | zero => omega
  | succ d =>
    rw [← funext (IwahoriSliceTrace.blkOf_singletons (m := d))] at hfix
    obtain ⟨z, hz, ⟨e⟩⟩ := standardIwahoriSquareIntegrableSteinberg.{u,v} F d A hi hsi hfix
    exact ⟨z, hz, ⟨SmoothRep.mkIso e⟩⟩

/-- Every irreducible tempered representation with a nonzero standard Iwahori
fixed space is a normalized product of unitary unramified Steinberg twists. -/
def StandardIwahoriTemperedSteinbergProductStatement : Prop :=
  ∀ (m : ℕ) (P : SmoothRep.{0,u,max u v} ℂ (GeneralLinear (m + 1) F.Carrier)),
    P.representation.IsIrreducible → (T).IsTempered P.representation →
    fixedVectors P.representation (J0 F.Carrier (blkOf (BlockShape.singletons (m + 1)))) ≠ ⊥ →
      ∃ (B : BlockShape (m + 1)) (z : Fin B.length → ℂˣ), (∀ i, ‖(z i : ℂ)‖ = 1) ∧
        Nonempty (P ≅ ((T).normalizedProductInductionFunctor B).obj
          (fun i => unramifiedSteinbergFactor.{u,v} F (z i) (B.size i) (B.positive i)))

set_option maxHeartbeats 850000 in
theorem standardIwahoriTemperedSteinbergProduct :
    StandardIwahoriTemperedSteinbergProductStatement.{u,v} F := by
  classical
  intro m P hi ht hfix
  obtain ⟨B, A, ha, ⟨e⟩⟩ := temperedBlockExhaustion.{u,v} F T (m + 1) (Nat.succ_pos m) P hi ht
  let I := J0 F.Carrier (blkOf (BlockShape.singletons (m + 1)))
  let ρ := fun i => (A i).representation
  obtain ⟨E⟩ := nonempty_equiv_toLocalFieldData_normalizedProductInduced T B ρ
  have hD : fixedVectors ((LocalFieldData.ofInstances F.Carrier).normalizedProductInduced B ρ) I ≠ ⊥ :=
    (fixedVectors_ne_bot_iff_of_equiv ((SmoothRep.equivOfIso e).trans E) I).mp hfix
  have hA := standardIwahoriInducedBlocks F.Carrier B ρ hD
  have hparams (i : Fin B.length) :=
    squareIntegrable_equiv_factor F (B.positive i) (A i) (ha i).1 (ha i).2.1 (hA i)
  choose z hz e' using hparams
  exact ⟨B, z, hz, ⟨e ≪≫ ((T).normalizedProductInductionFunctor B).mapIso
    (Pi.isoMk fun i => (e' i).some)⟩⟩

end Langlands.BaseChange
