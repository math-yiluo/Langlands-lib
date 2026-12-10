import Langlands.BaseChange.Unitary.FrobeniusCompletionTwist
import Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Coordinates for the field factors of a unitary datum
-/

set_option autoImplicit false

open Matrix Topology ValuativeRel
open Langlands.UnitaryDiscriminant

namespace Langlands.BaseChange.Unitary

noncomputable section

variable {n : ℕ}

/-- Invertible matrices defined over the valuation ring of a field. -/
abbrev integralMatrices (B : Type*) [Field B] [ValuativeRel B] (n : ℕ) :
    Subgroup (GL (Fin n) B) :=
  (GeneralLinearGroup.map (𝒪[B]).subtype).range

theorem mem_integralMatrices_iff {B : Type*} [Field B] [ValuativeRel B]
    (g : GL (Fin n) B) :
    g ∈ integralMatrices B n ↔
      (∀ i j, g.val i j ∈ 𝒪[B]) ∧ (∀ i j, (g⁻¹).val i j ∈ 𝒪[B]) := by
  have hrange : Set.range ((𝒪[B]).subtype : 𝒪[B] → B) = (𝒪[B] : Set B) := by
    ext x
    exact ⟨fun ⟨y, h⟩ => h ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [integralMatrices, generalLinear_mem_range_map Subtype.val_injective, hrange]
  rfl

namespace UnramifiedUnitaryDatum

variable (D : UnramifiedUnitaryDatum n)

/-- The matrix of a group element at a field factor. -/
abbrev matrixComponent (g : D.H) (w : D.W) : GL (Fin n) (D.B w) :=
  MulEquiv.piUnits g w

/-- The indices of the field factors preserved by the involution. -/
abbrev FixedIndex := {w : D.W // D.bar w = w}

/-- One index for each pair of field factors exchanged by the involution. -/
abbrev PairedIndex [LT D.W] := {w : D.W // w < D.bar w}

private def factorIndices [LinearOrder D.W] : D.FixedIndex ⊕ D.PairedIndex ⊕ D.PairedIndex ≃ D.W where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val fun w => D.bar w)
  invFun w :=
    if h : D.bar w = w then .inl ⟨w, h⟩
    else if h' : w < D.bar w then .inr (.inl ⟨w, h'⟩)
    else .inr (.inr ⟨D.bar w, by
      rw [D.bar_involutive w]
      exact lt_of_le_of_ne (le_of_not_gt h') h⟩)
  left_inv := by
    rintro (w | w | w)
    · dsimp only [Sum.elim_inl]
      rw [dite_eq_left w.property]
    · dsimp only [Sum.elim_inr, Sum.elim_inl]
      rw [dite_eq_right (ne_of_gt w.property), dite_eq_left w.property]
    · have h : ¬ D.bar (D.bar (w : D.W)) = D.bar w := by
        rw [D.bar_involutive w]
        exact w.property.ne
      have h' : ¬ D.bar (w : D.W) < D.bar (D.bar (w : D.W)) := by
        rw [D.bar_involutive w]
        exact w.property.not_gt
      dsimp only [Sum.elim_inr]
      rw [dite_eq_right h, dite_eq_right h']
      exact congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext (D.bar_involutive w))
  right_inv w := by
    dsimp only
    by_cases h : D.bar w = w
    · rw [dite_eq_left h]
      rfl
    · by_cases h' : w < D.bar w
      · rw [dite_eq_right h, dite_eq_left h']
        rfl
      · rw [dite_eq_right h, dite_eq_right h']
        exact D.bar_involutive w

private def componentExchange (w : D.W) :
    GL (Fin n) (D.B (D.bar w)) ≃ₜ* GL (Fin n) (D.B w) :=
  Units.mapContinuousMulEquiv
    { toMulEquiv := (D.c w).mapMatrix.toMulEquiv
      continuous_toFun := continuous_id.matrix_map (D.continuous_c w)
      continuous_invFun := continuous_id.matrix_map (D.continuous_c_symm w) }

/-- Coordinates with one matrix at each fixed factor and two matrices over a common field
at each exchanged pair. -/
abbrev FactorGroup [LT D.W] :=
  (∀ w : D.FixedIndex, GL (Fin n) (D.B w)) ×
    (∀ w : D.PairedIndex, GL (Fin n) (D.B w) × GL (Fin n) (D.B w))

private def pairedHomeomorph [LinearOrder D.W] :
    ((∀ w : D.PairedIndex, GL (Fin n) (D.B w)) ×
      (∀ w : D.PairedIndex, GL (Fin n) (D.B (D.bar w)))) ≃ₜ
      (∀ w : D.PairedIndex, GL (Fin n) (D.B w) × GL (Fin n) (D.B w)) where
  toFun x w := (x.1 w, D.componentExchange w (x.2 w))
  invFun x := (fun w => (x w).1, fun w => (D.componentExchange w).symm (x w).2)
  left_inv x := by ext w <;> simp
  right_inv x := by ext w <;> simp
  continuous_toFun := continuous_pi fun w =>
    ((continuous_apply w).comp continuous_fst).prodMk
      ((D.componentExchange w).continuous.comp ((continuous_apply w).comp continuous_snd))
  continuous_invFun := (continuous_pi fun w => continuous_fst.comp (continuous_apply w)).prodMk
    (continuous_pi fun w =>
      (D.componentExchange w).symm.continuous.comp (continuous_snd.comp (continuous_apply w)))

/-- The topological group isomorphism furnished by the fixed and exchanged factors. -/
def factorCoordinates [LinearOrder D.W] : D.H ≃ₜ* D.FactorGroup := by
  let e := D.factorIndices
  let X := fun s => GL (Fin n) (D.B (e s))
  let h := ContinuousMulEquiv.piUnits.toHomeomorph.trans
    ((Homeomorph.piCongrLeft (Y := fun w => GL (Fin n) (D.B w)) e).symm.trans
      ((Homeomorph.sumPiEquivProdPi _ _ X).trans
        ((Homeomorph.refl _).prodCongr
          ((Homeomorph.sumPiEquivProdPi _ _ (fun s => X (.inr s))).trans D.pairedHomeomorph))))
  exact
    { toHomeomorph := h
      map_mul' := fun g k => Prod.ext rfl (funext fun w => Prod.ext rfl
        (map_mul (D.componentExchange w) (D.matrixComponent g (D.bar w))
          (D.matrixComponent k (D.bar w)))) }

theorem factorCoordinates_fixed [LinearOrder D.W] (g : D.H) (w : D.FixedIndex) :
    (D.factorCoordinates g).1 w = D.matrixComponent g w := rfl

theorem factorCoordinates_paired [LinearOrder D.W] (g : D.H) (w : D.PairedIndex) :
    (D.factorCoordinates g).2 w =
      (D.matrixComponent g w,
        GeneralLinearGroup.map (D.c w).toRingHom (D.matrixComponent g (D.bar w))) := rfl

/-- The inverse transpose with conjugation by the form at a field factor. -/
abbrev factorFormTwist (w : D.W) : MulAut (GL (Fin n) (D.B w)) :=
  MulAut.conj (D.form w) * inverseTransposeAut

theorem matrixComponent_twist (g : D.H) (w : D.W) :
    D.matrixComponent (D.twist g) w = D.factorFormTwist w
      (GeneralLinearGroup.map (D.c w).toRingHom (D.matrixComponent g (D.bar w))) := by
  apply Units.ext
  change D.involution g⁻¹.val w = _
  rw [D.involution_apply]
  rfl

private theorem component_fixed_coeff {w v : D.W} (h : v = w)
    (c : D.B v ≃+* D.B w) (g : D.H) :
    GeneralLinearGroup.map c.toRingHom (D.matrixComponent g v) =
      generalLinearCoeffAut ((RingEquiv.cast h.symm).trans c) (D.matrixComponent g w) := by
  subst v
  rfl

theorem form_fixed_hermitian (w : D.FixedIndex) :
    (generalLinearCoeffAut (D.fixedConj w w.property) (D.form w)).val.transpose =
      (D.form w).val := by
  have h {w v : D.W} (hv : v = w) (c : D.B v ≃+* D.B w) :
      (generalLinearCoeffAut ((RingEquiv.cast hv.symm).trans c) (D.form w)).val.transpose =
        (GeneralLinearGroup.map c.toRingHom (D.form v)).val.transpose := by
    subst v
    rfl
  rw [h w.property]
  ext i j
  exact D.J_hermitian w i j

theorem factorCoordinates_twist_fixed [LinearOrder D.W] (g : D.H) (w : D.FixedIndex) :
    (D.factorCoordinates (D.twist g)).1 w =
      (D.factorFormTwist w * generalLinearCoeffAut (D.fixedConj w w.property) :
        MulAut (GL (Fin n) (D.B w))) ((D.factorCoordinates g).1 w) := by
  rw [factorCoordinates_fixed, factorCoordinates_fixed, D.matrixComponent_twist,
    D.component_fixed_coeff w.property]
  rfl

theorem factorCoordinates_twist_paired [LinearOrder D.W] (g : D.H) (w : D.PairedIndex) :
    (D.factorCoordinates (D.twist g)).2 w =
      (D.factorFormTwist w ((D.factorCoordinates g).2 w).2,
        (D.factorFormTwist w).symm ((D.factorCoordinates g).2 w).1) := by
  rw [factorCoordinates_paired, factorCoordinates_paired]
  apply Prod.ext (D.matrixComponent_twist g w)
  change GeneralLinearGroup.map (D.c w).toRingHom (D.matrixComponent (D.twist g) (D.bar w)) =
    (D.factorFormTwist w).symm (D.matrixComponent g w)
  have hJ : (GeneralLinearGroup.map (D.c w).toRingHom (D.form (D.bar w))).val.transpose =
      (D.form w).val := Matrix.ext (D.J_hermitian w)
  have hc : GeneralLinearGroup.map (D.c w).toRingHom (GeneralLinearGroup.map
        (D.c (D.bar w)).toRingHom (D.matrixComponent g (D.bar (D.bar w)))) =
      D.matrixComponent g w := by
    apply Units.ext
    ext i j
    exact D.c_involutive (fun v => g.val v i j) w
  rw [D.matrixComponent_twist, factorFormTwist, factorFormTwist,
    conjInverseTranspose_inv _ _ hJ, generalLinear_map_conjInverseTranspose, hc]

theorem map_component_mem_integralMatrices_iff (w : D.W) (g : GL (Fin n) (D.B (D.bar w))) :
    GeneralLinearGroup.map (D.c w).toRingHom g ∈ integralMatrices (D.B w) n ↔
      g ∈ integralMatrices (D.B (D.bar w)) n := by
  rw [mem_integralMatrices_iff, mem_integralMatrices_iff, ← map_inv]
  exact and_congr
    (forall₂_congr fun i j =>
      LocalField.valuation_le_one_map_iff (D.c w) (D.continuous_c w) (D.continuous_c_symm w)
        (g.val i j))
    (forall₂_congr fun i j =>
      LocalField.valuation_le_one_map_iff (D.c w) (D.continuous_c w) (D.continuous_c_symm w)
        ((g⁻¹).val i j))

theorem mem_KH_iff_factorCoordinates [LinearOrder D.W] (g : D.H) :
    g ∈ D.KH.subgroup ↔
      (∀ w : D.FixedIndex, (D.factorCoordinates g).1 w ∈ integralMatrices (D.B w) n) ∧
      (∀ w : D.PairedIndex, ((D.factorCoordinates g).2 w).1 ∈ integralMatrices (D.B w) n ∧
        ((D.factorCoordinates g).2 w).2 ∈ integralMatrices (D.B w) n) := by
  have h : g ∈ D.KH.subgroup ↔
      ∀ w, D.matrixComponent g w ∈ integralMatrices (D.B w) n := by
    change (g.val ∈ D.order ∧ g⁻¹.val ∈ D.order) ↔ _
    simp only [mem_integralMatrices_iff]
    exact ⟨fun hg w => ⟨hg.1 w, hg.2 w⟩, fun hg =>
      ⟨fun w => (hg w).1, fun w => (hg w).2⟩⟩
  rw [h, ← D.factorIndices.forall_congr_right]
  constructor
  · intro hg
    exact ⟨fun w => hg (.inl w), fun w => ⟨hg (.inr (.inl w)),
      (D.map_component_mem_integralMatrices_iff w _).mpr (hg (.inr (.inr w)))⟩⟩
  · rintro ⟨hf, hp⟩ (w | w | w)
    · exact hf w
    · exact (hp w).1
    · exact (D.map_component_mem_integralMatrices_iff w _).mp (hp w).2

end UnramifiedUnitaryDatum

end

end Langlands.BaseChange.Unitary
