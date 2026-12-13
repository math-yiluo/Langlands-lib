import Langlands.BaseChange.Unitary.BlockSimilitudeBaseChange
import Langlands.BaseChange.Unitary.SplitBlockSimilitude
import Langlands.GroupScheme.RelativeLevi.BlockPointDiagram

/-! # The block diagram over a splitting algebra -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.PartnerProjection

open GroupScheme Langlands.GeneralLinear AdjointPattern

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)] [∀ w, Algebra R (E w)]
  {c : ∀ w, E (bar w) →ₐ[R] E w}
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))
  (B : W → BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)

local notation "π₀" => inclusionHom c hc b (upper_le_blocks B hB)
local notation "t₀" => inclusionHom c hc b (diagonal_le (upper B hB))

/-- The diagonal projection cuts out the radical of the standard triangular subgroup
in the split coordinates of a partner projection. -/
def diagram (P : PartnerProjection c) :
    BlockPointModel.Diagram Unit n (T := diagonalGroup c hc b n) (t₀ ≫ π₀) π₀
      (diagonalHom B hB c hc b) where
  label _ i := ((B P.index).coordinateBlock i).val
  model := P.pointModel hc b B hB
  diagonal := P.diagonal_test hc b B hB
  triangular := P.triangular_test hc b B hB
  unipotent := P.unitriangular_test hc b B hB

variable (S : Type u) [CommRing S] [Algebra R S]
local notation "c₁" => baseChangePartnerConj bar c S
local notation "hc₁" => baseChangePartnerConj_involutive bar c hc S
local notation "F₁" => GroupScheme.baseChange (Spec.algebraMap R S)
local notation "T₁" => Functor.obj (CommGroupScheme.baseChange (Spec.algebraMap R S)) (diagonalGroup c hc b n)

private theorem compose_squares {X Y : Scheme.{u}} (F : GroupScheme X ⥤ GroupScheme Y)
    {A D H : GroupScheme X} {A' D' H' : GroupScheme Y}
    {t : A ⟶ D} {p : D ⟶ H} {t' : A' ⟶ D'} {p' : D' ⟶ H'}
    {a : F.obj A ⟶ A'} {d : F.obj D ⟶ D'} {h : F.obj H ⟶ H'}
    (ht : F.map t ≫ d = a ≫ t') (hp : F.map p ≫ h = d ≫ p') :
    F.map (t ≫ p) ≫ h = a ≫ t' ≫ p' := by
  rw [F.map_comp, Category.assoc, hp, ← Category.assoc, ht, Category.assoc]

set_option maxHeartbeats 1200000 in
/-- A partner projection on the extended coefficients supplies coordinates on the
pullbacks of the original three groups, with the original maps pulled back. -/
def baseChangeDiagram (P : PartnerProjection (E := fun w => S ⊗[R] E w) (bar := bar) c₁) :
    BlockPointModel.Diagram Unit n (T := T₁) ((F₁).map (t₀ ≫ π₀)) ((F₁).map π₀)
      ((F₁).map (diagonalHom B hB c hc b)) := by
  refine BlockPointModel.Diagram.ofIso
    (D := diagonalGroup (E := fun w => S ⊗[R] E w) c₁ hc₁ (fun w => (b w).baseChange S) n)
    ((blocks B hB).baseChangeIso c hc b S) ((upper B hB).baseChangeIso c hc b S)
    ((diagonal bar n).baseChangeIso c hc b S) ?_
    (baseChangeIso_inclusion c hc b S (upper_le_blocks B hB))
    (baseChangeIso_diagonal c hc b S B hB)
    (P.diagram hc₁ (fun w => (b w).baseChange S) B hB)
  exact compose_squares F₁ (baseChangeIso_inclusion c hc b S (diagonal_le (upper B hB)))
    (baseChangeIso_inclusion c hc b S (upper_le_blocks B hB))

end Langlands.BaseChange.Unitary.PartnerProjection
