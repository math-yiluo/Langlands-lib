import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportNorm
import Langlands.Algebra.ReducedNormEvaluation
import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Shimura.Unitary.Involution

/-! # Extending the away component of a regular triple to an adelic algebra unit -/

noncomputable section

open NumberField Filter Langlands.Global Langlands.CentralSimple
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_tmul)
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {p : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
local notation "Af" => PrimeToFiniteAdeles p
local notation "Ad" => Adeles ℚ
local notation "pr" v:max => changeCoefficients (A := A) (adeleProjection ℚ v)

/-- The restriction which forgets the real component and the component at `p`. -/
def awayRestriction (p : ℕ) : Adeles ℚ →ₐ[ℚ] PrimeToFiniteAdeles p where
  toFun x := primeToFiniteRestriction p x.2
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  commutes' _ := rfl

private theorem pad_scalar (a : Af) : ∃ b : Ad,
    awayRestriction p b = a ∧
    (∀ v, adeleProjection ℚ (.inl v) b = 0) ∧
    ∀ v : Global.FinitePlace ℚ, (p : 𝓞 ℚ) ∈ v.asIdeal → adeleProjection ℚ (.inr v) b = 0 := by
  classical
  let b : ∀ v : Global.FinitePlace ℚ, FiniteCompletion ℚ v := fun v =>
    if hv : (p : 𝓞 ℚ) ∉ v.asIdeal then a ⟨v, hv⟩ else 0
  have hb : ∀ᶠ v in cofinite, b v ∈ v.adicCompletionIntegers ℚ := by
    apply eventually_cofinite.mpr
    apply ((eventually_cofinite.mp a.property).image Subtype.val).subset
    intro v hv
    change b v ∉ v.adicCompletionIntegers ℚ at hv
    dsimp only [b] at hv
    split at hv
    · rename_i h
      exact ⟨⟨v, h⟩, hv, rfl⟩
    · exact (hv (v.adicCompletionIntegers ℚ).zero_mem).elim
  refine ⟨(0, ⟨b, hb⟩), ?_, fun _ => rfl, ?_⟩
  · apply Subtype.ext
    funext v
    change b v.1 = a v
    exact dite_eq_left v.property
  · intro v hv
    change b v = 0
    exact dite_eq_right (not_not.mpr hv)

private theorem pad_tensor (x : Af ⊗[ℚ] A) : ∃ y : Ad ⊗[ℚ] A,
    changeCoefficients (awayRestriction p) y = x ∧
    (∀ v, (pr (.inl v)) y = 0) ∧
    ∀ v : Global.FinitePlace ℚ, (p : 𝓞 ℚ) ∈ v.asIdeal → (pr (.inr v)) y = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    obtain ⟨b, h, h₁, h₂⟩ := pad_scalar a
    exact ⟨b ⊗ₜ[ℚ] t, by rw [changeCoefficients_tmul, h],
      fun v => by rw [changeCoefficients_tmul, h₁, TensorProduct.zero_tmul],
      fun v hv => by rw [changeCoefficients_tmul, h₂ _ hv, TensorProduct.zero_tmul]⟩
  | add x y hx hy =>
    obtain ⟨u, hu, hu₁, hu₂⟩ := hx
    obtain ⟨v, hv, hv₁, hv₂⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv], fun w => by rw [map_add, hu₁, hv₁, add_zero],
      fun w hw => by rw [map_add, hu₂ _ hw, hv₂ _ hw, add_zero]⟩

variable [Module.Finite ℚ A]

private theorem ext_restriction {x y : Ad ⊗[ℚ] A}
    (h : changeCoefficients (awayRestriction p) x = changeCoefficients (awayRestriction p) y)
    (hi : ∀ v, (pr (.inl v)) x = (pr (.inl v)) y)
    (hf : ∀ v : Global.FinitePlace ℚ, (p : 𝓞 ℚ) ∈ v.asIdeal → (pr (.inr v)) x = (pr (.inr v)) y) :
    x = y := by
  let b := Module.finBasis ℚ A
  apply (b.baseChange Ad).repr.injective
  apply Finsupp.ext
  intro i
  have he (v : Place ℚ) (hv : (pr v) x = (pr v) y) :=
    congrArg (fun z => (b.baseChange (placeCompletion ℚ v)).repr z i) hv
  apply Prod.ext
  · funext v
    have H := he (.inl v) (hi v)
    simp only [changeCoefficients, ReducedNorm.coordinates_naturality] at H
    exact H
  · apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    by_cases hv : (p : 𝓞 ℚ) ∈ v.asIdeal
    · have H := he (.inr v) (hf v hv)
      simp only [changeCoefficients, ReducedNorm.coordinates_naturality] at H
      exact H
    · have H := congrArg (fun z => (b.baseChange Af).repr z i) h
      simp only [changeCoefficients, ReducedNorm.coordinates_naturality] at H
      exact congrArg (fun a : Af => a ⟨v, hv⟩) H

omit [Module.Finite ℚ A] in
private theorem fill (a : A) (x : Af ⊗[ℚ] A) : ∃ y : Ad ⊗[ℚ] A,
    changeCoefficients (awayRestriction p) y = x ∧
    (∀ v, (pr (.inl v)) y = 1 ⊗ₜ[ℚ] a) ∧
    ∀ v : Global.FinitePlace ℚ, (p : 𝓞 ℚ) ∈ v.asIdeal → (pr (.inr v)) y = 1 ⊗ₜ[ℚ] a := by
  obtain ⟨z, h, hi, hf⟩ := pad_tensor (x - (1 : Af) ⊗ₜ[ℚ] a)
  exact ⟨z + 1 ⊗ₜ[ℚ] a, by rw [map_add, h, changeCoefficients_tmul, map_one, sub_add_cancel],
    fun v => by rw [map_add, hi, zero_add, changeCoefficients_tmul, map_one],
    fun v hv => by rw [map_add, hf _ hv, zero_add, changeCoefficients_tmul, map_one]⟩

theorem exists_adelic_extension (a : Aˣ) (x : (Af ⊗[ℚ] A)ˣ) : ∃ y : (Ad ⊗[ℚ] A)ˣ,
    changeCoefficients (awayRestriction p) y.val = x.val ∧
    (∀ v, (pr (.inl v)) y.val = 1 ⊗ₜ[ℚ] a.val) ∧
    ∀ v : Global.FinitePlace ℚ, (p : 𝓞 ℚ) ∈ v.asIdeal → (pr (.inr v)) y.val = 1 ⊗ₜ[ℚ] a.val := by
  obtain ⟨y, h, hi, hf⟩ := fill a.val x.val
  obtain ⟨z, g, gi, gf⟩ := fill (a⁻¹).val (x⁻¹).val
  refine ⟨⟨y, z, ?_, ?_⟩, h, hi, hf⟩
  · apply ext_restriction (p := p)
    · rw [map_mul, h, g, Units.mul_inv, map_one]
    · intro v
      rw [map_mul, hi, gi, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul, map_one]
      rfl
    · intro v hv
      rw [map_mul, hf v hv, gf v hv, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul, map_one]
      rfl
  · apply ext_restriction (p := p)
    · rw [map_mul, g, h, Units.inv_mul, map_one]
    · intro v
      rw [map_mul, gi, hi, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul, map_one]
      rfl
    · intro v hv
      rw [map_mul, gf v hv, hf v hv, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul, map_one]
      rfl

/-- Transfer a local-to-adelic conjugacy principle to the prime-to-`p` algebra. -/
theorem isConj_of_adelic (a : Aˣ) (x : (Af ⊗[ℚ] A)ˣ)
    (hc : ∀ y : (Ad ⊗[ℚ] A)ˣ, (∀ v : Place ℚ,
        IsConj (extendUnit (F := ℚ) (placeCompletion ℚ v) a)
          (Units.map (pr v).toMonoidHom y)) → IsConj (extendUnit (F := ℚ) Ad a) y)
    (hl : ∀ w : PrimeToFinitePlace p, IsConj (extendUnit (F := ℚ) (FiniteCompletion ℚ w.val) a)
      (Units.map (component w).toMonoidHom x)) : IsConj (extendUnit (F := ℚ) Af a) x := by
  obtain ⟨y, h, hi, hf⟩ := exists_adelic_extension a x
  have hy : IsConj (extendUnit (F := ℚ) Ad a) y := by
    apply hc
    rintro (v | v)
    · have he : Units.map (pr (.inl v)).toMonoidHom y =
          extendUnit (F := ℚ) (placeCompletion ℚ (.inl v)) a := Units.ext (hi v)
      rw [he]
    · by_cases hv : (p : 𝓞 ℚ) ∈ v.asIdeal
      · have he : Units.map (pr (.inr v)).toMonoidHom y =
            extendUnit (F := ℚ) (placeCompletion ℚ (.inr v)) a := Units.ext (hf _ hv)
        rw [he]
      · let w : PrimeToFinitePlace p := ⟨v, hv⟩
        have he : Units.map (pr (.inr v)).toMonoidHom y =
            Units.map (component w).toMonoidHom x := by
          apply Units.ext
          change (pr (.inr v)) y.val = component w x.val
          rw [← h]
          exact DFunLike.congr_fun (AlgebraInvolution.changeCoefficients_comp
            (A := A) (awayRestriction p) (PrimeToFiniteAdeleCoordinates.eval p w)) y.val
        rw [he]
        exact hl w
  let j := Units.map (changeCoefficients (A := A) (awayRestriction p)).toMonoidHom
  have h₁ : j (extendUnit (F := ℚ) Ad a) = extendUnit (F := ℚ) Af a := by
    apply Units.ext
    change changeCoefficients (awayRestriction p) (1 ⊗ₜ[ℚ] a.val) = 1 ⊗ₜ[ℚ] a.val
    rw [changeCoefficients_tmul, map_one]
  have h₂ : j y = x := Units.ext h
  rw [← h₁, ← h₂]
  exact j.map_isConj hy

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
