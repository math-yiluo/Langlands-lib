import Langlands.Endoscopy.CoTempered.VirtualGamma
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.Endoscopy.Parameter.TemperedProduct
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! # Equality of tensor gamma quotients from the character identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Filter _root_.Topology StandardParameter Matrix
open scoped Kronecker
universe u v

namespace StandardParameter
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {n m : ℕ}

private theorem reindex_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) : trace (reindex e e M) = trace M :=
  Equiv.sum_comp e.symm (fun i => M i i)

theorem tensor_character (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (ρ : LRep nonarchimedean (weilSubgroup F E) m) (t : weilSubgroup F E × SL₂) :
    character (tensorL φ ρ) t = character φ t * character ρ t := by
  change trace (reindex finProdFinEquiv finProdFinEquiv ((φ.val t).val ⊗ₖ (ρ.val t).val)) = _
  rw [reindex_trace, trace_kronecker]
  rfl

theorem class_eq_of_character_eq {φ ρ : LRep nonarchimedean (weilSubgroup F E) n}
    (hφ : (matrixObject φ.val).representation.IsSemisimpleRepresentation)
    (hρ : (matrixObject ρ.val).representation.IsSemisimpleRepresentation)
    (h : ∀ t, character φ t = character ρ t) : lClassOf φ = lClassOf ρ := by
  have he : (matrixObject φ.val).representation.character =
      (matrixObject ρ.val).representation.character := by
    funext t
    change LinearMap.trace ℂ _ (toLin' (φ.val t).val) = LinearMap.trace ℂ _ (toLin' (ρ.val t).val)
    rw [trace_toLin'_eq, trace_toLin'_eq]
    exact h t
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq hφ hρ he
  let g : ComplexGL n := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine Quotient.sound ⟨g, fun t => ?_⟩
  change g * φ.val t = ρ.val t * g
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin g = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' t)

private theorem binary_sum (hsum : SumGammaStatement.{u,v})
    (φ : LRep nonarchimedean (weilSubgroup F E) n) (ρ : LRep nonarchimedean (weilSubgroup F E) m) :
    ∃ χ : LRep nonarchimedean (weilSubgroup F E) (n + m),
      (∀ t, character χ t = character φ t + character ρ t) ∧
      ∀ ψ μ w, normalizedGamma.{u,v} F E χ ψ μ w =
        normalizedGamma.{u,v} F E φ ψ μ w * normalizedGamma.{u,v} F E ρ ψ μ w := by
  let s : Fin 2 → Piece F E := ![⟨n, φ⟩, ⟨m, ρ⟩]
  let e : (Σ i, Fin (s i).1) ≃ Fin (n + m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin, Fintype.card_fin]
    rfl)
  obtain ⟨χ, hχ⟩ := directSumL (fun i => (s i).2) e
  refine ⟨χ, ?_, ?_⟩
  · intro t
    rw [character, hχ, reindex_trace, trace_blockDiagonal', Fin.sum_univ_two]
    rfl
  · have hg := (hsum F E χ (fun i => (s i).2) e 1 (by
      intro t
      rw [hχ, Units.val_one, one_mul, mul_one])).2
    intro ψ μ w
    rw [hg, Fin.prod_univ_two]
    rfl

end StandardParameter

theorem virtualGamma : VirtualGammaStatement.{u,v} := by
  intro hsum p hp F E hss k n m δ φ ρ φ' ρ' h ψ μ z
  obtain ⟨A, hA, gA⟩ := binary_sum hsum (tensorL δ φ) (tensorL δ ρ')
  obtain ⟨B, hB, gB⟩ := binary_sum hsum (tensorL δ ρ) (tensorL δ φ')
  have he : lClassOf A = lClassOf B := by
    apply class_eq_of_character_eq (hss A) (hss B)
    intro t
    rw [hA, hB, tensor_character, tensor_character, tensor_character, tensor_character]
    linear_combination character δ t * h t
  have hg : normalizedGamma.{u,v} F E A ψ μ = normalizedGamma.{u,v} F E B ψ μ :=
    congrArg (classGamma.{u,v} F E ψ μ) he
  have hne := normalizedGamma_eventually_ne_zero.{u,v} (tensorL δ ρ) ψ μ z
  have hne' := normalizedGamma_eventually_ne_zero.{u,v} (tensorL δ ρ') ψ μ z
  have eq : tensorGammaRatio.{u,v} δ φ ρ ψ μ =ᶠ[𝓝[≠] z] tensorGammaRatio.{u,v} δ φ' ρ' ψ μ := by
    filter_upwards [hne, hne'] with w hw hw'
    apply (div_eq_div_iff hw hw').mpr
    rw [← gA, hg, gB, mul_comm]
  refine ⟨eq, ?_⟩
  intro hm
  subst m
  have hx : φ' = ρ' := by
    apply Subtype.ext
    ext t i j
    exact Fin.elim0 i
  subst φ'
  filter_upwards [eq, hne'] with w hw hw'
  rw [hw]
  exact div_self hw'

end Langlands.Endoscopy.CoTempered
