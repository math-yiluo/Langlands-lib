import Langlands.Shimura.PEL.RegularFormClasses

/-! # Transport of locally standard regular forms -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.LocallyStandardRegularForm

open Global

variable {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
  {σ : AlgebraInvolution ℚ A} {τ : AlgebraInvolution ℚ B} (e : A ≃ₐ[ℚ] B)
  (he : ∀ a, e (σ a) = τ (e a))

include he in
private theorem baseChange_congr_involution (R : Type) [CommRing R] [Algebra ℚ R]
    (z : R ⊗[ℚ] A) :
    let f := Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e
    f (σ.baseChange R z) = τ.baseChange R (f z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul r a =>
    change r ⊗ₜ[ℚ] e (σ a) = r ⊗ₜ[ℚ] τ (e a)
    rw [he]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An algebra equivalence intertwining the involutions carries a locally
standard form to the form with the transported unit. -/
def map (s : LocallyStandardRegularForm σ) : LocallyStandardRegularForm τ where
  unit := Units.map e.toMonoidHom s.unit
  symmetric := (he s.unit).symm.trans (congrArg e s.symmetric)
  real_factor := by
    obtain ⟨g, hg⟩ := s.real_factor
    let f := Algebra.TensorProduct.congr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ) e
    refine ⟨Units.map f.toMonoidHom g, ?_⟩
    have h := congrArg f hg
    rw [map_mul, baseChange_congr_involution e he ℝ] at h
    exact h
  finite_factor := by
    obtain ⟨c, g, hg⟩ := s.finite_factor
    let f := Algebra.TensorProduct.congr (AlgEquiv.refl : FiniteAdeles ℚ ≃ₐ[FiniteAdeles ℚ]
      FiniteAdeles ℚ) e
    refine ⟨c, Units.map f.toMonoidHom g, ?_⟩
    have h := congrArg f hg
    rw [map_mul, map_mul, f.commutes, baseChange_congr_involution e he (FiniteAdeles ℚ)] at h
    exact h

@[simp] theorem map_unit (s : LocallyStandardRegularForm σ) :
    (map e he s).unit = Units.map e.toMonoidHom s.unit := rfl

include he in
private theorem symm_intertwines (b : B) : e.symm (τ b) = σ (e.symm b) := by
  apply e.injective
  simp [he]

private theorem unit_injective :
    Function.Injective (unit : LocallyStandardRegularForm σ → Aˣ) := by
  intro s t h
  cases s
  cases t
  cases h
  rfl

private def equiv : LocallyStandardRegularForm σ ≃ LocallyStandardRegularForm τ where
  toFun := map e he
  invFun := map e.symm (symm_intertwines e he)
  left_inv s := by
    apply unit_injective
    apply Units.ext
    exact e.symm_apply_apply _
  right_inv s := by
    apply unit_injective
    apply Units.ext
    exact e.apply_symm_apply _

private theorem classOf_map_eq {s t : LocallyStandardRegularForm σ}
    (h : classOf σ s = classOf σ t) : classOf τ (map e he s) = classOf τ (map e he t) := by
  obtain ⟨g, c, hc, h⟩ := (classOf_eq_iff σ s t).1 h
  refine (classOf_eq_iff τ _ _).2 ⟨Units.map e.toMonoidHom g, c, hc, ?_⟩
  change e (g : A) * e (s.unit : A) * τ (e (g : A)) =
    e (t.unit : A) * algebraMap ℚ B (c : ℚ)
  simpa only [map_mul, he, e.commutes] using congrArg e h

/-- Transport preserves and reflects positive rational congruence, and
therefore induces an equivalence of the actual form class sets. -/
def classesEquiv : Classes σ ≃ Classes τ :=
  Quotient.congr (equiv e he) fun s t => by
    constructor
    · intro h
      exact Quotient.exact (classOf_map_eq e he (Quotient.sound h))
    · intro h
      let f := equiv e he
      have h' : classOf τ (f s) = classOf τ (f t) := Quotient.sound h
      have h'' : classOf σ (f.symm (f s)) = classOf σ (f.symm (f t)) :=
        classOf_map_eq e.symm (symm_intertwines e he) h'
      have hst : classOf σ s = classOf σ t := by
        simpa only [Equiv.symm_apply_apply] using h''
      exact Quotient.exact hst

@[simp] theorem classesEquiv_classOf (s : LocallyStandardRegularForm σ) :
    classesEquiv e he (classOf σ s) = classOf τ (map e he s) := rfl

end Langlands.Shimura.PEL.LocallyStandardRegularForm
