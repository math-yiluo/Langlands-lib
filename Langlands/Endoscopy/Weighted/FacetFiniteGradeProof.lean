import Langlands.Endoscopy.Weighted.FacetDescent

/-! # Finiteness of the common Lie grade -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard _root_.Polynomial

universe i x y r

/-- In a finite-dimensional vector space, the solutions of `Ψ w = Γ w` form a finite set
when `Ψ` is injective and linear, `Γ` is additive and semilinear over `φ`, and `φ` has
finitely many fixed points. -/
theorem finite_setOf_linear_eq_semilinear {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (φ : K →+* K) (hφ : {c : K | φ c = c}.Finite)
    (Ψ : V →ₗ[K] V) (hΨ : Function.Injective Ψ) (Γ : V →+ V)
    (hΓ : ∀ (c : K) (w : V), Γ (c • w) = φ c • Γ w) :
    {w : V | Ψ w = Γ w}.Finite := by
  classical
  set S := {w : V | Ψ w = Γ w}
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K S
  have : Finite b := hli.finite
  let : Fintype b := Fintype.ofFinite b
  have hcoord : ∀ w ∈ S, ∃ c : b → K, (∀ i, φ (c i) = c i) ∧ ∑ i, c i • (i : V) = w := by
    intro w hw
    have hw' : w ∈ Submodule.span K b := hspan ▸ Submodule.subset_span hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_iff_of_fintype.mp hw'
    refine ⟨c, ?_, hc⟩
    have hfix : ∑ i, φ (c i) • (i : V) = w := by
      apply hΨ
      calc Ψ (∑ i, φ (c i) • (i : V)) = ∑ i, φ (c i) • Γ (i : V) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, (hbS i.2 : Ψ i = Γ i)]
        _ = Γ w := by
            rw [← hc, map_sum]
            exact Finset.sum_congr rfl fun i _ => (hΓ _ _).symm
        _ = Ψ w := hw.symm
    have h0 : ∑ i, (φ (c i) - c i) • (i : V) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hfix, hc, sub_self]
    intro i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 i)
  choose! f hf₁ hf₂ using hcoord
  have : Finite {c : K | φ c = c} := hφ.to_subtype
  have hinj : Function.Injective
      (fun w : S => fun i : b => (⟨f w i, hf₁ w w.2 i⟩ : {c : K | φ c = c})) := by
    intro w w' h
    apply Subtype.ext
    rw [← hf₂ w w.2, ← hf₂ w' w'.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg Subtype.val (congrFun h i)
    simp only at this
    rw [this]
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

/-- The residue Frobenius `z ↦ z ^ q` of a finite field `k` has finitely many fixed points
in the algebraic closure. -/
theorem finite_frobenius_fixed (k : Type r) [Field k] [Fintype k] :
    {c : AlgebraicClosure k |
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) :
        AlgebraicClosure k →+* AlgebraicClosure k) c = c}.Finite := by
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  refine (Polynomial.finite_setOfPred_isRoot
    (FiniteField.X_pow_card_sub_X_ne_zero (AlgebraicClosure k) hq)).subset ?_
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  change c ^ Fintype.card k = c at hc
  simp [IsRoot, hc]

/-- A tame operator acts semilinearly on each graded line. -/
theorem onGrade_mul {k : Type r} [Field k] (τ : TameOperator k) (s : ℚ)
    (c z : AlgebraicClosure k) : τ.onGrade s (c * z) = τ.gamma c * τ.onGrade s z := by
  change τ.multiplier s * τ.gamma (c * z) = τ.gamma c * (τ.multiplier s * τ.gamma z)
  rw [map_mul]
  ring

/-- **Finiteness of the common grade.** The equations of the tame operator formed by the
residue Frobenius and the trivial inertia family place the grade in the solution set of a
Frobenius-semilinear equation in the finite-dimensional space of graded coordinates over
the algebraic closure. -/
theorem finiteGrade : FiniteGradeStatement.{i,x,y,r} := by
  intro D R k _ _ t v d
  let : Fintype k := Fintype.ofFinite k
  let : Fintype R := Fintype.ofFinite R
  set γ : Gal(AlgebraicClosure k/k) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  set τ : TameOperator k := ⟨γ, 1⟩
  let Ψ : Residues R k →ₗ[AlgebraicClosure k] Residues R k :=
    { toFun := fun z => (z.1.comp (t.weight τ).toLinearMap, fun a => z.2 (t.index τ a))
      map_add' := fun z w => Prod.ext (LinearMap.ext fun χ => by simp)
        (funext fun a => by simp)
      map_smul' := fun c z => Prod.ext (LinearMap.ext fun χ => by simp)
        (funext fun a => by simp) }
  have hΨ : Function.Injective Ψ := by
    intro z w h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
    · have := LinearMap.congr_fun h₁ ((t.weight τ).symm χ)
      simpa [Ψ] using this
    · have := congrFun h₂ ((t.index τ).symm a)
      simpa [Ψ] using this
  let Γ : Residues R k →+ Residues R k :=
    { toFun := fun z => ((τ.onGrade d).comp z.1,
        fun a => (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a))
      map_zero' := Prod.ext (LinearMap.ext fun χ => by simp) (funext fun a => by simp)
      map_add' := fun z w => Prod.ext (LinearMap.ext fun χ => by simp)
        (funext fun a => by simp [mul_add]) }
  have hΓ : ∀ (c : AlgebraicClosure k) (z : Residues R k),
      Γ (c • z) = (γ : AlgebraicClosure k →+* AlgebraicClosure k) c • Γ z := by
    intro c z
    refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
    · change τ.onGrade d (c * z.1 χ) = γ c * τ.onGrade d (z.1 χ)
      exact onGrade_mul τ d c (z.1 χ)
    · change (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (c * z.2 a) =
        γ c * ((t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a))
      rw [onGrade_mul τ]
      change _ * (γ c * _) = _
      ring
  have hfin := finite_setOf_linear_eq_semilinear (γ : AlgebraicClosure k →+* AlgebraicClosure k)
    (finite_frobenius_fixed k) Ψ hΨ Γ hΓ
  refine (hfin.subset ?_).to_subtype
  intro z hz
  obtain ⟨-, -, h₁, h₂⟩ := hz
  exact Prod.ext (LinearMap.ext fun χ => h₁ τ χ) (funext fun a => h₂ τ a)

end Langlands.Endoscopy.Weighted.Facet
