import Langlands.Representation.Plancherel.TranslatedCoefficientInverse

/-! # Naturality of translated coefficient fibers under inducing transport -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

universe u uV

open CategoryTheory
open scoped TensorProduct

namespace Langlands.Plancherel.TranslatedCoefficientValue

open Aubert.General Induction ActualConjugateLeviTensor

variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  {P M U Q N W : Subgroup H}
  (g : H) (hM : ∀ x : H, x ∈ N ↔ g⁻¹ * x * g ∈ M)

set_option hygiene false in
local notation "cA" A:max => (conjugationFunctor g hM).obj A

variable {A B : SmoothRep.{0, u, uV} ℂ M}

/-- Conjugation uses the same vector and functional on each pure tensor, so
commutes with transport of the inducing equivalence. -/
theorem conjugateValue_natural (e : A.representation.Equiv B.representation)
    (t : CoefficientTensor A) :
    conjugateValue g hM B (coefficientTensorCongr e t) =
      coefficientTensorCongr
        (SmoothRep.equivOfIso ((conjugationFunctor g hM).mapIso (SmoothRep.mkIso e)))
        (conjugateValue g hM A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v ℓ => rfl
  | add t s ht hs => simp only [map_add, ht, hs]

variable [LocallyCompactSpace H] [SecondCountableTopology H]
  (h : IsSemidirectDecomposition P M U) (k : IsSemidirectDecomposition Q N W)
  (hP : ∀ x : H, x ∈ Q ↔ g⁻¹ * x * g ∈ P)
  (hW : ∀ x : H, x ∈ W ↔ g⁻¹ * x * g ∈ U)
  (hc : IsClosed (U : Set H)) (hc' : IsClosed (W : Set H))
  (hu : IsUnimodularModulus U hc) (hu' : IsUnimodularModulus W hc')
  [CompactSpace (LeftQuotient P)] [CompactSpace (LeftQuotient Q)]

set_option hygiene false in
local notation "L" A:max => CoefficientConjugation.leviCoefficientLeftTranslation
  h k g hP hM hW hc hc' hu hu' A
set_option hygiene false in
local notation "E" A:max => productInducedCoefficientLeviEquiv k hc' A hu'
set_option hygiene false in
local notation "ev₀" A:max => Induction.eval (P.prod P)
  (leviInflatedInducingRepresentation (h.prod h) (hc.prod hc)
    (productLeviObject A (A).contragredient))
set_option hygiene false in
local notation "ev₁" A:max => Induction.eval (Q.prod Q)
  (inducingRepresentation (k.prod k) (hc'.prod hc')
    (productLeviObject A (A).contragredient))
set_option hygiene false in
local notation "C" A:max a:max => ((L A).trans
  (E (cA A)).symm).trans (productInducedCoefficientTransport k hc' a)

variable {X Y : SmoothRep.{0, u, uV} ℂ N}

private theorem normalizedTranslated_eval (a : (cA A).representation.Equiv X.representation)
    (f : leviProductInducedCoefficientObject h hc A) (x : H × H) :
    (ev₁ X) ((C A a) f) x =
      coefficientTensorCongr a (conjugateValue g hM A ((ev₀ A) f ((g, g)⁻¹ * x))) := by
  have he := productInducedCoefficientLeviEquiv_eval k hc' (cA A) hu'
    ((E (cA A)).symm ((L A) f)) x
  rw [Representation.Equiv.apply_symm_apply] at he
  exact (productInducedCoefficientTransport_eval k hc' a _ x).trans
    (congrArg (coefficientTensorCongr a) (he.symm.trans
      (leviCoefficientLeftTranslation_eval h k g hP hM hW hc hc' hu hu' A f x)))

/-- Inducing transport commutes with the change from the positive Levi fiber
to the conjugate normalized fiber. The two identifications of the conjugate
inducing objects may be chosen independently. -/
theorem normalizedTranslated_natural (e : A.representation.Equiv B.representation)
    (a : (cA A).representation.Equiv X.representation)
    (b : (cA B).representation.Equiv Y.representation)
    (c : X.representation.Equiv Y.representation)
    (hX : X.IsAdmissible) (hi : X.representation.IsIrreducible)
    (f : leviProductInducedCoefficientObject h hc A) :
    (C B b) (coefficientCongr h hc hu e f) =
      productInducedCoefficientTransport k hc' c ((C A a) f) := by
  let e' := SmoothRep.equivOfIso ((conjugationFunctor g hM).mapIso (SmoothRep.mkIso e))
  have htrans : coefficientTensorCongr (e'.trans b) = coefficientTensorCongr (a.trans c) :=
    coefficientTensorCongr_eq_of_admissible (isAdmissible_of_equiv a.symm hX)
      ((isIrreducible_iff_of_equiv a).mpr hi) _ _
  have ht (t : CoefficientTensor A) :
      coefficientTensorCongr b (conjugateValue g hM B (coefficientTensorCongr e t)) =
        coefficientTensorCongr c (coefficientTensorCongr a (conjugateValue g hM A t)) := by
    rw [conjugateValue_natural g hM e t, ← coefficientTensorCongr_trans e' b, htrans,
      coefficientTensorCongr_trans a c]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (ev₁ Y) ((C B b) (coefficientCongr h hc hu e f)) x =
    (ev₁ Y) (productInducedCoefficientTransport k hc' c ((C A a) f)) x
  refine (normalizedTranslated_eval g hM h k hP hW hc hc' hu hu' b _ x).trans ?_
  rw [coefficientCongr_eval]
  exact (ht _).trans
    ((productInducedCoefficientTransport_eval k hc' c _ x).trans
      (congrArg (coefficientTensorCongr c)
        (normalizedTranslated_eval g hM h k hP hW hc hc' hu hu' a f x))).symm

end Langlands.Plancherel.TranslatedCoefficientValue
