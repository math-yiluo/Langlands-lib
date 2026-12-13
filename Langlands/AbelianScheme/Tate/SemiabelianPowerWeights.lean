import Langlands.AbelianScheme.Tate.SemiabelianModelWeights
import Langlands.LinearAlgebra.SquareZeroMonodromyFiltration

/-! # Semiabelian weights for iterates and changes of frame -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Tate.PrimeAdic Langlands.Cohomology.Weights
open scoped CategoryTheory.MonObj Padic TensorProduct

namespace Langlands.AbelianScheme

open Langlands.LinearAlgebra
open private weights_of_exact from Langlands.AbelianScheme.Tate.SemiabelianModelWeights

private theorem scalarKernel_pow {M V W : Type*} [Field M] [AddCommGroup V] [Module M V]
    [AddCommGroup W] [Module M W] {T : Module.End M V} {U : Module.End M W}
    {p : V →ₗ[M] W} {a : M} (h : HasScalarKernel T U p a) (n : ℕ) :
    HasScalarKernel (T ^ n) (U ^ n) p (a ^ n) := by
  induction n with
  | zero => simp [HasScalarKernel]; rfl
  | succ n ih =>
    rw [pow_succ' T, pow_succ' U, pow_succ' a]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, ih.1,
        ← LinearMap.comp_assoc, h.1, LinearMap.comp_assoc]
    · rw [Module.End.mul_apply, ih.2 x hx, map_smul, h.2 x hx, smul_smul, mul_comm]

/-- The expected weight decomposition for every positive iterate and every
complex scalar extension of the coefficient field. -/
def HasSemiabelianPowerWeights {M V D : Type*} [Field M] [AddCommGroup V] [Module M V]
    [AddCommGroup D] [Module M D] (q : ℕ) (T : Module.End M V) (i : D →ₗ[M] V) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ [Algebra M ℂ],
    HasSemiabelianWeights (q ^ m) ((T ^ m).baseChange ℂ) (i.baseChange ℂ)

namespace SplitSemiabelianPresentation

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k]
  {J : CommGroupScheme (Spec (.of k))} (P : SplitSemiabelianPresentation J)
  {H : Grp (Over (Spec (.of F)))} (j : J.toGrp ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj H)
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "o" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "T" => modelTateAction j ℓ (CategoryTheory.End.asHom (arithmeticFrobeniusTest F k))
local notation "ι" => rationalMap o ℓ (toricHom P)
local notation "π" => rationalMap o ℓ (CommGroupScheme.groupHom (quotientMap P))

/-- The common power on a split presentation gives the same choice of exponent
for all complex embeddings and their subsequent Frobenius iterates. -/
theorem exists_hasSemiabelianPowerWeights (hℓ : (ℓ : k) ≠ 0)
    (h : P.HasModelFrobeniusPower j ℓ) :
    ∃ n : ℕ, 0 < n ∧ HasSemiabelianPowerWeights (Nat.card F ^ n) (T ^ n) (ι) := by
  obtain ⟨M, hM, A, w, n, r, hn, hr, hq, ht, ha⟩ := h
  have hMℓ : (ℓ : M) ≠ 0 := fun h0 => hℓ (by simpa using congrArg (algebraMap M k) h0)
  obtain ⟨g, hg⟩ := exists_hasRelativeDimension_of_field A
  have := rationalTateAtClosure_finite hg hMℓ
  let p := w.toLinearMap.comp π
  have he : Function.Exact ι p := by
    intro x
    change w (π x) = 0 ↔ _
    rw [map_eq_zero_iff w w.injective, P.rationalTate_exact ℓ x]
  have hp : LinearAlgebra.HasScalarKernel (T ^ n) (rationalTateFrobenius A ℓ ^ r) p
      ((Nat.card F ^ n : ℕ) : ℚ_[ℓ]) := by
    refine ⟨LinearMap.ext fun x => (ha x).symm, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := (he x).mp hx
    rw [ht, Nat.cast_smul_eq_nsmul]
  refine ⟨n, hn, ?_⟩
  intro m hm alg
  have hp' := (scalarKernel_pow hp m).baseChange ℂ
  rw [← Nat.cast_pow, map_natCast, ← pow_mul (rationalTateFrobenius A ℓ)] at hp'
  have hf : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨hs, hw⟩ := rationalTateFrobenius_pow_isSemisimple_and_hasWeilEigenvalues A ℓ hMℓ
    (Nat.mul_pos hr hm)
  refine weights_of_exact (p := p.baseChange ℂ) (one_lt_pow₀ (one_lt_pow₀ hf hn.ne') hm.ne')
    (Module.Flat.lTensor_exact ℂ he) hp' hs ?_
  rw [hq, ← pow_mul]
  exact hw

end SplitSemiabelianPresentation

namespace Tate

variable {M V W : Type} [Field M] [AddCommGroup V] [Module M V]
  [AddCommGroup W] [Module M W]

/-- A common power and filtration for all complex scalar extensions. -/
def HasUniformTateFiltration (T H : Module.End M V) (q : ℕ) : Prop :=
  ∃ (Y D : Type) (_ : AddCommGroup Y) (_ : Module M Y) (_ : AddCommGroup D) (_ : Module M D)
    (d : ℕ) (U : Module.End M Y) (e : Y →ₗ[M] V) (i : D →ₗ[M] Y), 0 < d ∧
      HasSquareZeroFiltration (T ^ d) (H - 1) U e i ∧ HasSemiabelianPowerWeights (q ^ d) U i

private theorem intertwine_pow {T : Module.End M V} {T' : Module.End M W}
    (f : V ≃ₗ[M] W) (h : ∀ x, f (T x) = T' (f x)) (d : ℕ) (x : V) :
    f ((T ^ d) x) = (T' ^ d) (f x) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ' T, pow_succ' T', Module.End.mul_apply, h, ih, Module.End.mul_apply]

/-- Transfer a comparison through a frame that matches a positive power
of the first operator and the second operator itself. -/
theorem HasUniformTateFiltration.of_equiv_pow {T H : Module.End M V} {T' H' : Module.End M W}
    {q r : ℕ} (h : HasUniformTateFiltration T' H' (q ^ r)) (hr : 0 < r)
    (f : V ≃ₗ[M] W) (ht : ∀ x, f ((T ^ r) x) = T' (f x)) (hh : ∀ x, f (H x) = H' (f x)) :
    HasUniformTateFiltration T H q := by
  obtain ⟨Y, D, _, _, _, _, d, U, e, i, hd, ⟨he, hn, hi, hu⟩, hw⟩ := h
  refine ⟨Y, D, _, _, _, _, r * d, U, f.symm.toLinearMap.comp e, i, Nat.mul_pos hr hd,
    ⟨f.symm.injective.comp he, ?_, ?_, ?_⟩, by rw [pow_mul]; exact hw⟩
  · intro x
    rw [← map_eq_zero_iff f f.injective, LinearMap.sub_apply, Module.End.one_apply, map_sub, hh]
    change (H' - 1) (f x) = 0 ↔ _
    rw [hn (f x)]
    exact exists_congr fun y => f.symm_apply_eq.symm
  · ext x
    change (∃ z, (H - 1) z = x) ↔ ∃ z, f.symm (e (i z)) = x
    have hrange : (∃ z, (H - 1) z = x) ↔ f x ∈ LinearMap.range (H' - 1) := by
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨f z, by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hh]⟩
      · rintro ⟨z, hz⟩
        obtain ⟨y, rfl⟩ := f.surjective z
        exact ⟨y, f.injective (by rw [← hz]; simp only [LinearMap.sub_apply,
          Module.End.one_apply, map_sub, hh])⟩
    rw [hrange, hi]
    exact exists_congr fun y => f.symm_apply_eq.symm
  · ext x
    apply f.injective
    simp only [pow_mul, LinearMap.comp_apply, LinearEquiv.coe_coe, intertwine_pow f ht,
      f.apply_symm_apply]
    exact DFunLike.congr_fun hu x

end Tate
end Langlands.AbelianScheme
