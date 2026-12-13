import Langlands.BaseChange.Unitary.BlockSimilitudeSchemes
import Langlands.Shimura.Unitary.SimilitudeSchemeBaseChangeMaps

/-! # Base change of block similitude schemes and their maps -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.AdjointPattern

open GeneralLinear Shimura MatrixPattern GroupScheme Shimura.AlgebraInvolution.SchemeModel

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)]
  [∀ w, Algebra R (E w)] (p : AdjointPattern bar n)
  (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (S : Type u) [CommRing S] [Algebra R S]

local notation "c₁" => baseChangePartnerConj bar c S
local notation "hc₁" => baseChangePartnerConj_involutive bar c hc S
local notation "F₁" => GroupScheme.baseChange (Spec.algebraMap R S)

/-- The pullback is given by the same pattern with coefficients extended entrywise. -/
def baseChangeIso : (F₁).obj (p.group c hc b) ≅
    p.group (E := fun w => S ⊗[R] E w) c₁ hc₁ (fun w => (b w).baseChange S) :=
  presentedBaseChange (CommRingCat.of S) (p.adjoint c hc)
    (p.adjoint (E := fun w => S ⊗[R] E w) c₁ hc₁) (p.entryBasis b) (p.entryBasis (fun w => (b w).baseChange S))
    (piBaseChangeEquiv R E p.rel p.refl p.trans S)
    (piBaseChangeEquiv_antidiagonalPatternAdjoint bar c hc p.rel p.refl p.trans p.stable S)

variable {p} {q : AdjointPattern bar n}

set_option maxHeartbeats 800000 in
theorem baseChangeIso_inclusion (h : p ≤ q) :
    (F₁).map (inclusionHom c hc b h) ≫ (q.baseChangeIso c hc b S).hom =
      (p.baseChangeIso c hc b S).hom ≫ inclusionHom (E := fun w => S ⊗[R] E w) c₁ hc₁ (fun w => (b w).baseChange S) h := by
  refine presentedBaseChange_naturality (CommRingCat.of S) (p.adjoint c hc) (q.adjoint c hc)
    (p.adjoint (E := fun w => S ⊗[R] E w) c₁ hc₁) (q.adjoint (E := fun w => S ⊗[R] E w) c₁ hc₁)
    (p.entryBasis b) (q.entryBasis b) (p.entryBasis (fun w => (b w).baseChange S))
    (q.entryBasis (fun w => (b w).baseChange S))
    (piBaseChangeEquiv R E p.rel p.refl p.trans S)
    (piBaseChangeEquiv_antidiagonalPatternAdjoint bar c hc p.rel p.refl p.trans p.stable S)
    (piBaseChangeEquiv R E q.rel q.refl q.trans S)
    (piBaseChangeEquiv_antidiagonalPatternAdjoint bar c hc q.rel q.refl q.trans q.stable S)
    (inclusion h) (fun _ => rfl) (inclusion h) (fun _ => rfl) ?_
  intro x
  apply Subtype.ext
  funext w i j
  rw [piBaseChangeEquiv_tmul_apply]
  exact (piBaseChangeEquiv_tmul_apply R E p.rel p.refl p.trans S 1 x w i j).symm

variable (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)

private theorem diagonal_square (x : (upper B hB).algebra R E) :
    let t := diagonal bar n
    let a := upper B hB
    let f : a.algebra R E →ₐ[R] t.algebra R E := piDiagonalProjection (upper_antisymm B hB)
    let g : a.algebra S (fun w => S ⊗[R] E w) →ₐ[S] t.algebra S (fun w => S ⊗[R] E w) :=
      piDiagonalProjection (upper_antisymm B hB)
    piBaseChangeEquiv R E t.rel t.refl t.trans S (1 ⊗ₜ[R] f x) =
      g (piBaseChangeEquiv R E a.rel a.refl a.trans S (1 ⊗ₜ[R] x)) := by
  intro t a f g
  apply Subtype.ext
  funext w i j
  rw [piBaseChangeEquiv_tmul_apply]
  have h₁ : (f x).val w i j = if i = j then x.val w i i else 0 :=
    piDiagonalProjection_apply (upper_antisymm B hB) x w i j
  have h₂ (y : a.algebra S (fun w => S ⊗[R] E w)) :
      (g y).val w i j = if i = j then y.val w i i else 0 :=
    piDiagonalProjection_apply (upper_antisymm B hB) y w i j
  rw [h₁, h₂, piBaseChangeEquiv_tmul_apply]
  split <;> simp

set_option maxHeartbeats 800000 in
theorem baseChangeIso_diagonal :
    (F₁).map (diagonalHom B hB c hc b) ≫ ((diagonal bar n).baseChangeIso c hc b S).hom =
      ((upper B hB).baseChangeIso c hc b S).hom ≫
        diagonalHom (E := fun w => S ⊗[R] E w) B hB c₁ hc₁ (fun w => (b w).baseChange S) := by
  unfold baseChangeIso diagonalHom
  apply presentedBaseChange_naturality (CommRingCat.of S)
  exact diagonal_square S B hB

end Langlands.BaseChange.Unitary.AdjointPattern
