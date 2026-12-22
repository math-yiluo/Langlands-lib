import Langlands.Endoscopy.Parameter.ArthurBlocksProof
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.CoTempered.InitialWeilMatchProof
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

noncomputable section
namespace Langlands.Endoscopy.CoTempered.InitialOrdinary
open Parameter Parameter.LocalKind Matrix
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical

universe u w

private def weightSum (n : ℕ+) (s : ℝ) : ℝ :=
  ∑ j : Fin n, s ^ ((n.val : ℤ) - 1 - 2 * (j.val : ℤ))

private theorem torusTrace (n : ℕ+) (s : ℝ) (hs : s ≠ 0) :
    trace (GlobalGL.arthurHom n (SpecialLinearGroup.diag2 (s : ℂ)
      (Complex.ofReal_ne_zero.mpr hs))).val = (weightSum n s : ℂ) := by
  simp only [trace,diag_apply,GlobalGL.arthurHom_apply,ArthurBlocks.arthurEntry_diag2,
    ↓reduceIte,weightSum,Complex.ofReal_sum,Complex.ofReal_zpow]

private theorem weightBounds (n : ℕ+) {s : ℝ} (hs : 1 ≤ s) :
    s ^ (n.val-1) ≤ weightSum n s ∧ weightSum n s ≤ (n.val : ℝ) * s ^ (n.val-1) := by
  let f := fun j : Fin n => s ^ ((n.val : ℤ) - 1 - 2 * (j.val : ℤ))
  have hn := n.pos
  have h0 : f 0 = s ^ (n.val - 1) := by
    simp only [f, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    rw [← zpow_natCast, Nat.cast_sub (by omega : 1 ≤ n.val),Nat.cast_one]
  constructor
  · rw [← h0]
    exact Finset.single_le_sum (f := f) (fun j _ => zpow_nonneg (by linarith : 0 ≤ s) _)
      (Finset.mem_univ 0)
  · calc
      _ ≤ ∑ _ : Fin n, s ^ (n.val-1) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← zpow_natCast, Nat.cast_sub (by omega : 1 ≤ n.val)]
        exact zpow_le_zpow_right₀ hs (by omega)
      _ = _ := by simp

private theorem lengthLe (n m : ℕ+) (a b : ℕ) (hb : 0 < b)
    (he : ∀ d, (a : ℂ) * trace (GlobalGL.arthurHom n d).val =
      (b : ℂ) * trace (GlobalGL.arthurHom m d).val) : m.val ≤ n.val := by
  by_contra! hlt
  let s : ℝ := (a : ℝ) * n.val + 1
  have hs : 1 ≤ s := by unfold s; exact le_add_of_nonneg_left (by positivity)
  have hp : 0 < s := by linarith
  have h := he (SpecialLinearGroup.diag2 (s : ℂ) (Complex.ofReal_ne_zero.mpr hp.ne'))
  rw [torusTrace n s hp.ne',torusTrace m s hp.ne'] at h
  have h' : (a : ℝ) * weightSum n s = (b : ℝ) * weightSum m s := by exact_mod_cast h
  have hn := n.pos
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  apply (ne_of_lt _ ) h'
  calc
    _ ≤ (a : ℝ) * (n.val * s ^ (n.val-1)) :=
      mul_le_mul_of_nonneg_left (weightBounds n hs).2 (by positivity)
    _ < s * s ^ (n.val-1) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (by unfold s; linarith) (by positivity)
    _ = s ^ n.val := by rw [← pow_succ',Nat.sub_add_cancel hn]
    _ ≤ s ^ (m.val-1) := pow_le_pow_right₀ hs (by omega)
    _ ≤ (b : ℝ) * s ^ (m.val-1) := le_mul_of_one_le_left (by positivity) hb'
    _ ≤ _ := mul_le_mul_of_nonneg_left (weightBounds m hs).1 (by positivity)

theorem matchLabel {G : Type u} [Group G] [TopologicalSpace G] {W : Type w}
    (basis : W ↪ IrreducibleBasis.{u,0} G) {a b : ℕ} {m n : ℕ+} {x y : W}
    (ρ : G →* ComplexGL a) (σ : G →* ComplexGL b)
    (hi : (matrixObject ρ).IsIrreducible) (hi' : (matrixObject σ).IsIrreducible)
    (hl : matrixConstituents ρ = {basis x}) (hl' : matrixConstituents σ = {basis y})
    (hb : 0 < b)
    (he : ∀ w d, trace (ρ w).val * trace (GlobalGL.arthurHom n d).val =
      trace (σ w).val * trace (GlobalGL.arthurHom m d).val) : x = y ∧ n = m := by
  have h : ∀ d, (a : ℂ) * trace (GlobalGL.arthurHom n d).val =
      (b : ℂ) * trace (GlobalGL.arthurHom m d).val := fun d => by simpa using he 1 d
  have ha : 0 < a := by
    have hh : a * n.val = b * m.val := by
      have hh := h 1
      simp at hh
      exact_mod_cast hh
    have := m.pos
    exact Nat.pos_of_mul_pos_right (hh.symm ▸ Nat.mul_pos hb this)
  have hn : n = m := Subtype.ext (le_antisymm (lengthLe m n b a ha fun d => (h d).symm)
    (lengthLe n m a b hb h))
  subst m
  refine ⟨?_,rfl⟩
  have htr (w : G) : trace (ρ w).val = trace (σ w).val := by
    have hw := he w 1
    simp only [map_one,Units.val_one,trace_one,Fintype.card_fin] at hw
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr n.pos.ne') hw
  have hc : (matrixObject ρ).representation.character = (matrixObject σ).representation.character := by
    funext w
    change LinearMap.trace ℂ _ (toLin' (ρ w).val) = LinearMap.trace ℂ _ (toLin' (σ w).val)
    rw [trace_toLin'_eq,trace_toLin'_eq,htr]
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (ρ := (matrixObject ρ).representation) (σ := (matrixObject σ).representation)
    (by rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]; infer_instance)
    (by rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]; infer_instance) hc
  apply basis.injective
  apply Multiset.singleton_inj.mp
  rw [← hl,← hl']
  unfold matrixConstituents at hl hl' ⊢
  split at hl
  next hcρ =>
    split at hl'
    next hcσ =>
      rw [dite_eq_left hcρ, dite_eq_left hcσ]
      exact weilConstituents_equiv e
    next => simp at hl'
  next => simp at hl

end Langlands.Endoscopy.CoTempered.InitialOrdinary
