import Langlands.AbelianScheme.RationalTateProjectedIntertwiner
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Batteries.Tactic.OpenPrivate

/-! # Simultaneous rational descent of intertwining equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianScheme.RationalTateIsomorphism

open Tate.PrimeAdic AbelianVariety
open private rationalDifference tateDifference tateDifference_naturality from
  Langlands.AbelianVariety.FiniteField.RationalTateVirtualFrobenius

set_option autoImplicit false

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem coeff_mem_ker {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℚ ℚ_[ℓ])
    (D : Module.End ℚ M) (z : ℚ_[ℓ] ⊗[ℚ] M) (hz : D.baseChange ℚ_[ℓ] z = 0) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b z i ∈ D.ker := by
  have h : D (TensorProduct.equivFinsuppOfBasisLeft b z i) =
      TensorProduct.equivFinsuppOfBasisLeft b (D.baseChange ℚ_[ℓ] z) i := by
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul c x => simp only [LinearMap.baseChange_tmul,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add x y hx hy => simp only [_root_.map_add, Finsupp.add_apply, hx, hy]
  rw [LinearMap.mem_ker, h, hz, _root_.map_zero, Finsupp.zero_apply]

universe u

variable {S : Scheme.{u}} {A B : AbelianScheme S} (T : Over S) (ℓ : ℕ) [Fact ℓ.Prime]

/-- If a Tate isomorphism comes from extended rational Hom and the realization is faithful
on that space, a rational morphism inducing an isomorphism can preserve every rational
intertwining equation satisfied by the given Tate isomorphism simultaneously. -/
theorem exists_simultaneous_intertwiner [Module.Finite ℚ_[ℓ] (Rational A T ℓ)]
    (hinj : Function.Injective (extendRationalTateHomMapAt A B ℓ T))
    (g : Rational A T ℓ ≃ₗ[ℚ_[ℓ]] Rational B T ℓ)
    (hg : g.toLinearMap ∈ (extendRationalTateHomMapAt A B ℓ T).range) :
    ∃ F : RationalTateIsomorphism T ℓ A B, ∀ (x : End0 A) (y : End0 B),
      g.toLinearMap ∈ linearIntertwiners (rationalEndAction T ℓ A x) (rationalEndAction T ℓ B y) →
      F.hom ∈ rationalIntertwiners x y := by
  classical
  obtain ⟨z, hz⟩ := hg
  let b := Module.Free.chooseBasis ℚ ℚ_[ℓ]
  let c := TensorProduct.equivFinsuppOfBasisLeft b z
  let U := Submodule.span ℚ (Set.range c)
  have hu : z ∈ (U.subtype.baseChange ℚ_[ℓ]).range := by
    have hc := (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at hc
    rw [← hc]
    apply Submodule.sum_mem
    intro i _
    have hi : c i ∈ U := Submodule.subset_span (Set.mem_range_self i)
    exact ⟨b i ⊗ₜ[ℚ] (⟨c i, hi⟩ : U), LinearMap.baseChange_tmul _ _ _⟩
  obtain ⟨w, hw⟩ := hu
  let L := (extendRationalTateHomMapAt A B ℓ T).comp (U.subtype.baseChange ℚ_[ℓ])
  have hL : L w = g.toLinearMap := by
    unfold L
    rw [LinearMap.comp_apply, hw, hz]
  obtain ⟨f, hf⟩ := PadicTensor.exists_bijective L w (by rw [hL]; exact g.bijective)
  change Function.Bijective ((1 : ℚ_[ℓ]) • rationalHomMap T ℓ f.val) at hf
  rw [one_smul] at hf
  refine ⟨⟨f.val, hf⟩, fun x y hxy => ?_⟩
  have hd : (rationalDifference x y).baseChange ℚ_[ℓ] z = 0 := by
    apply hinj
    rw [_root_.map_zero, ← LinearMap.comp_apply, tateDifference_naturality,
      LinearMap.comp_apply, hz]
    exact hxy
  have hle : U ≤ rationalIntertwiners x y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact coeff_mem_ker b (rationalDifference x y) z hd i
  exact hle f.property

end Langlands.AbelianScheme.RationalTateIsomorphism
