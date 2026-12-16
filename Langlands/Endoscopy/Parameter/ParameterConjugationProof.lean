import Langlands.Endoscopy.Parameter.ParameterConjugationStatement

/-! # Invariance of local parameter conditions under change of basis -/

namespace Langlands.Endoscopy.Parameter

universe u

variable {N : ℕ}

/-- An intertwiner on the Weil restriction transports all three Weil tests. -/
private theorem weil_tests_iff {W : Type u} [TopologicalSpace W]
    (r r' : W → ComplexGL N) (g : ComplexGL N) (h : ∀ w, g * r w = r' w * g) :
    (SemisimpleOnWeil r ↔ SemisimpleOnWeil r') ∧ (Continuous r ↔ Continuous r') ∧
    (BoundedOnWeil r ↔ BoundedOnWeil r') := by
  refine ⟨?_, ?_⟩
  · apply forall_congr'
    intro w
    apply LinearEquiv.isSemisimple_iff _ _ (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
    change Matrix.toLin' g.val ∘ₗ Matrix.toLin' (r w).val =
      Matrix.toLin' (r' w).val ∘ₗ Matrix.toLin' g.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact congrArg (fun t : ComplexGL N => Matrix.toLin' t.val) (h w)
  · let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    have he : r' = e ∘ r := by
      funext w
      change r' w = g * r w * g⁻¹
      rw [h w, mul_inv_cancel_right]
    rw [he]
    refine ⟨e.comp_continuous_iff.symm, ?_⟩
    rw [BoundedOnWeil, BoundedOnWeil, Set.range_comp, ← e.image_closure, e.isCompact_image]

open MvPolynomial

/-- Each entry is polynomial in the chosen coordinates of the input. -/
private def PolynomialEntries {X σ : Type} (c : X → σ → ℂ) (r : X → ComplexGL N) : Prop :=
  ∀ i j : Fin N, ∃ p : MvPolynomial σ ℂ, ∀ x, (r x).val i j = eval (c x) p

private theorem polynomialEntries_conj {X σ : Type} (c : X → σ → ℂ)
    (r r' : X → ComplexGL N) (g : ComplexGL N) (h : ∀ x, g * r x = r' x * g)
    (hr : PolynomialEntries c r) : PolynomialEntries c r' := by
  unfold PolynomialEntries at hr
  choose p hp using hr
  intro i j
  refine ⟨∑ l : Fin N, (∑ k : Fin N, C (g.val i k) * p k l) * C ((g⁻¹).val l j), ?_⟩
  intro x
  have hx : r' x = g * r x * g⁻¹ := by rw [h x, mul_inv_cancel_right]
  rw [hx]
  change (g.val * (r x).val * (g⁻¹).val) i j = _
  simp only [Matrix.mul_apply, hp, map_sum, map_mul, eval_C]

private theorem polynomialEntries_iff {X σ : Type} (c : X → σ → ℂ)
    (r r' : X → ComplexGL N) (g : ComplexGL N) (h : ∀ x, g * r x = r' x * g) :
    PolynomialEntries c r ↔ PolynomialEntries c r' := by
  refine ⟨polynomialEntries_conj c r r' g h, polynomialEntries_conj c r' r g⁻¹ ?_⟩
  intro x
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h x, mul_inv_cancel_right]

/-- Conjugacy preserves each local parameter test, as well as their defining conjunctions. -/
theorem parameterConjugation : ParameterConjugationStatement.{u} := by
  intro k W _ _ N
  constructor
  · intro φ φ' g h
    obtain ⟨hs, hc, hb⟩ := weil_tests_iff (lWeil φ) (lWeil φ') g (fun w => h (weilIn k W w))
    have ha : AlgebraicL φ ↔ AlgebraicL φ' :=
      polynomialEntries_iff entries (fun d => φ (deligneIn k W d)) (fun d => φ' (deligneIn k W d))
        g (fun d => h (deligneIn k W d))
    exact ⟨hs, hc, ha, hb, and_congr hs (and_congr hc ha)⟩
  · intro ψ ψ' g h
    obtain ⟨hs, hc, hb⟩ := weil_tests_iff (aWeil ψ) (aWeil ψ') g (fun w => h (weilIn k W w, 1))
    have ha : AlgebraicA ψ ↔ AlgebraicA ψ' := by
      simpa only [PolynomialEntries, AlgebraicA, Prod.forall] using
        polynomialEntries_iff (fun x : SL₂ × SL₂ => jointEntries x.1 x.2)
          (fun x => ψ (deligneIn k W x.1, x.2)) (fun x => ψ' (deligneIn k W x.1, x.2)) g
          (fun x => h (deligneIn k W x.1, x.2))
    have hr : IsRepresentation ψ ↔ IsRepresentation ψ' := and_congr hs (and_congr hc ha)
    exact ⟨hs, hc, ha, hb, hr, and_congr hr hb⟩

end Langlands.Endoscopy.Parameter
