import Langlands.Endoscopy.Weighted.FacetGeometricGrading
import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof

/-! # Eigenvalue criteria for the inertia-fixed graded coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe i x y r

namespace TameOperator

variable {k : Type r} [Field k]

/-- Inertia multipliers are nonzero. -/
theorem multiplier_ne_zero (τ : TameOperator k) (s : ℚ) : τ.multiplier s ≠ 0 := by
  unfold multiplier
  split
  · exact zpow_ne_zero _ (Units.ne_zero _)
  · exact one_ne_zero

end TameOperator

namespace Facet

open Nonstandard

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

namespace Transport

variable (t : Transport R k) (v : ToralPoint D ℚ)

theorem act_fst (τ : TameOperator k) (z : Residues R k) (χ : D.X) :
    (t.act v τ z).1 χ = z.1 ((t.weight τ).symm χ) := rfl

theorem act_snd (τ : TameOperator k) (z : Residues R k) (b : R) :
    (t.act v τ z).2 b = (t.residue τ ((t.index τ).symm b) : AlgebraicClosure k) *
      τ.multiplier (-v (D.datum.root ((t.index τ).symm b))) * z.2 ((t.index τ).symm b) := rfl

/-- The action of a tame operator on the coordinates is linear over the
algebraic closure. -/
theorem act_smul (τ : TameOperator k) (c : AlgebraicClosure k) (z : Residues R k) :
    t.act v τ (c • z) = c • t.act v τ z := by
  refine Prod.ext (LinearMap.ext fun χ => rfl) (funext fun b => ?_)
  change _ * _ * (c * z.2 _) = c * (_ * _ * z.2 _)
  ring

theorem act_add (τ : TameOperator k) (z z' : Residues R k) :
    t.act v τ (z + z') = t.act v τ z + t.act v τ z' := by
  refine Prod.ext (LinearMap.ext fun χ => rfl) (funext fun b => ?_)
  change _ * _ * (z.2 _ + z'.2 _) = _ * _ * z.2 _ + _ * _ * z'.2 _
  ring

/-- The action of a tame operator on the coordinates as a linear map over the
algebraic closure. -/
def actLinear (τ : TameOperator k) :
    Residues R k →ₗ[AlgebraicClosure k] Residues R k where
  toFun := t.act v τ
  map_add' := t.act_add v τ
  map_smul' := t.act_smul v τ

theorem actLinear_apply (τ : TameOperator k) (z : Residues R k) :
    t.actLinear v τ z = t.act v τ z := rfl

theorem act_iterate_smul (τ : TameOperator k) (c : AlgebraicClosure k) (n : ℕ)
    (z : Residues R k) : (t.act v τ)^[n] (c • z) = c • (t.act v τ)^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, act_smul, ih]

/-- An eigenvector of the action is an eigenvector of its iterates. -/
theorem act_iterate_of_eq_smul {τ : TameOperator k} {c : AlgebraicClosure k} {z : Residues R k}
    (h : t.act v τ z = c • z) (n : ℕ) : (t.act v τ)^[n] z = c ^ n • z := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ n ih => rw [Function.iterate_succ_apply', ih, act_smul, h, smul_smul, pow_succ]

variable {t v} [Finite k]

/-- At a depth whose denominator is divisible by the residue characteristic,
the inertia-fixed coordinates vanish when the root values of the position are
tame. -/
theorem eq_zero_of_mem_geometricGrade
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) {d : ℚ}
    (hd : ringChar k ∣ d.den) {z : Residues R k} (hz : z ∈ t.geometricGrade v d) : z = 0 := by
  obtain ⟨h₁, h₂, -, -⟩ := hz
  refine Prod.ext (h₁ hd) (funext fun a => h₂ a ?_)
  by_contra h
  have e := TransportGeneration.tame_add h (htame a)
  rw [rootDepth, sub_add_cancel] at e
  exact e hd

/-- At a tame depth `d`, a coordinate vector is inertia-fixed of depth `d`
exactly when every tame operator `τ` with trivial Galois part acts on it by
the inverse of the multiplier of `τ` at `d`. -/
theorem mem_geometricGrade_iff_smul_act
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) {d : ℚ}
    (hd : ¬ ringChar k ∣ d.den) (z : Residues R k) :
    z ∈ t.geometricGrade v d ↔
      ∀ τ : TameOperator k, τ.gamma = 1 → τ.multiplier d • t.act v τ z = z := by
  have hneg : ∀ a : R, ¬ ringChar k ∣ (-v (D.datum.root a)).den := fun a => by
    rw [Rat.neg_den]
    exact htame a
  have hdepth : ∀ (τ : TameOperator k) (a : R), τ.multiplier (rootDepth v d a) =
      τ.multiplier d * τ.multiplier (-v (D.datum.root a)) := fun τ a => by
    rw [rootDepth, sub_eq_add_neg, TransportGeneration.multiplier_add τ hd (hneg a)]
  constructor
  · rintro ⟨-, -, h₃, h₄⟩ τ hτ
    refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun b => ?_)
    · have e := h₃ τ hτ ((t.weight τ).symm χ)
      rw [LinearEquiv.apply_symm_apply, TransportGeneration.onGrade_eq, hτ,
        AlgEquiv.one_apply] at e
      change τ.multiplier d * z.1 ((t.weight τ).symm χ) = z.1 χ
      exact e.symm
    · have e := h₄ τ hτ ((t.index τ).symm b)
      rw [Equiv.apply_symm_apply, TransportGeneration.onGrade_eq, hτ, AlgEquiv.one_apply,
        hdepth] at e
      change τ.multiplier d * ((t.residue τ ((t.index τ).symm b) : AlgebraicClosure k) *
        τ.multiplier (-v (D.datum.root ((t.index τ).symm b))) * z.2 ((t.index τ).symm b)) =
          z.2 b
      rw [e]
      ring
  · intro H
    refine ⟨fun h => absurd h hd, fun a h => ?_, fun τ hτ χ => ?_, fun τ hτ a => ?_⟩
    · exact absurd h (by rw [rootDepth, sub_eq_add_neg]; exact TransportGeneration.tame_add hd (hneg a))
    · have e := congrArg (fun y : Residues R k => y.1 (t.weight τ χ)) (H τ hτ)
      change τ.multiplier d * z.1 ((t.weight τ).symm (t.weight τ χ)) = z.1 (t.weight τ χ) at e
      rw [LinearEquiv.symm_apply_apply] at e
      rw [TransportGeneration.onGrade_eq, hτ, AlgEquiv.one_apply, ← e]
    · have e := congrArg (fun y : Residues R k => y.2 (t.index τ a)) (H τ hτ)
      change τ.multiplier d * ((t.residue τ ((t.index τ).symm (t.index τ a)) :
        AlgebraicClosure k) * τ.multiplier (-v (D.datum.root ((t.index τ).symm (t.index τ a)))) *
          z.2 ((t.index τ).symm (t.index τ a))) = z.2 (t.index τ a) at e
      rw [Equiv.symm_apply_apply] at e
      rw [TransportGeneration.onGrade_eq, hτ, AlgEquiv.one_apply, hdepth, ← e]
      ring

/-- The grade criterion for a generating inertia operator. Let `τ₀` have
trivial Galois part, with multiplier `ζ ^ n` at every depth `s` with
`s * m = n`, and suppose that the action of every tame operator `τ` with
trivial Galois part is an iterate `c` of the action of `τ₀`, with multipliers
the `c`-th powers of those of `τ₀` at the depths in `m⁻¹ ℤ`. Then for
`d * m = n` the inertia-fixed coordinates of depth `d` are the
`ζ ^ (-n)`-eigenvectors of the action of `τ₀`. -/
theorem mem_geometricGrade_iff_act_eq
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    {τ₀ : TameOperator k} {m : ℕ} {ζ : AlgebraicClosure k} (hm : (m : k) ≠ 0)
    (hτ₀ : τ₀.gamma = 1)
    (hmul : ∀ (s : ℚ) (n : ℤ), s * m = n → τ₀.multiplier s = ζ ^ n)
    (hgen : ∀ τ : TameOperator k, τ.gamma = 1 → ∃ c : ℕ, t.act v τ = (t.act v τ₀)^[c] ∧
      ∀ (s : ℚ) (n : ℤ), s * m = n → τ.multiplier s = τ₀.multiplier s ^ c)
    {d : ℚ} {n : ℤ} (hdn : d * m = n) (z : Residues R k) :
    z ∈ t.geometricGrade v d ↔ t.act v τ₀ z = ζ ^ (-n) • z := by
  have hd : ¬ ringChar k ∣ d.den := fun h =>
    hm ((ringChar.spec k m).mpr (h.trans (TransportGeneration.den_dvd_of_mul_eq hdn).1))
  have hζ : ζ ^ n ≠ 0 := by
    rw [← hmul d n hdn]
    exact TameOperator.multiplier_ne_zero τ₀ d
  rw [mem_geometricGrade_iff_smul_act htame hd, zpow_neg]
  constructor
  · intro H
    have e := H τ₀ hτ₀
    rw [hmul d n hdn] at e
    conv_rhs => rw [← e]
    rw [smul_smul, inv_mul_cancel₀ hζ, one_smul]
  · intro H τ hτ
    obtain ⟨c, hc, hcm⟩ := hgen τ hτ
    rw [hc, act_iterate_of_eq_smul t v H c, hcm d n hdn, hmul d n hdn, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hζ, one_pow, one_smul]

/-- The support of the inertia-fixed grades. Let `τ₁` have trivial Galois part
and act trivially on the coordinates, and suppose that a tame depth at which
`τ₁` has multiplier one lies in `m⁻¹ ℤ`. Then a depth with a nonzero
inertia-fixed coordinate vector lies in `m⁻¹ ℤ`. -/
theorem exists_mul_eq_of_mem_geometricGrade
    (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    {τ₁ : TameOperator k} {m : ℕ} (hτ₁ : τ₁.gamma = 1) (hact : t.act v τ₁ = id)
    (hdet : ∀ s : ℚ, ¬ ringChar k ∣ s.den → τ₁.multiplier s = 1 → ∃ n : ℤ, s * m = n)
    {d : ℚ} {z : Residues R k} (hz : z ∈ t.geometricGrade v d) (hz0 : z ≠ 0) :
    ∃ n : ℤ, d * m = n := by
  by_cases hd : ringChar k ∣ d.den
  · exact absurd (eq_zero_of_mem_geometricGrade htame hd hz) hz0
  refine hdet d hd ?_
  have e := (mem_geometricGrade_iff_smul_act htame hd z).mp hz τ₁ hτ₁
  rw [hact, id] at e
  by_contra hne
  apply hz0
  have h' : (τ₁.multiplier d - 1) • z = 0 := by rw [sub_smul, one_smul, e, sub_self]
  calc z = (τ₁.multiplier d - 1)⁻¹ • ((τ₁.multiplier d - 1) • z) := by
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
    _ = 0 := by rw [h', smul_zero]

end Transport

end Facet
end Langlands.Endoscopy.Weighted
