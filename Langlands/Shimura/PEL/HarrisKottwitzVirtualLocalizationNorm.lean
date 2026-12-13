import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationParity
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesProof

/-! # Prescribing quadratic norm classes from rational parity -/

noncomputable section

open scoped TensorProduct
open Langlands.Global (Place FinitePlace placeCompletion)
open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root
open Langlands.ClassFieldTheory.Global Filter

namespace Langlands.CentralSimple

open private exists_norm_factor quadratic_isAbelianGalois from
  Langlands.Algebra.CentralSimple.NumberFieldUnitaryConjugateRepresentativesProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (L : Type) [Field L] [NumberField L]

/-- The rational number `d` is a norm after extension to `R`. -/
def IsRationalTensorNorm (R : Type) [CommRing R] [Algebra ℚ R] (d : ℚ) : Prop :=
  ∃ z : (R ⊗[ℚ] L)ˣ, Algebra.norm R z.val = algebraMap ℚ R d

theorem IsRationalTensorNorm.map {R F : Type} [CommRing R] [CommRing F]
    [Algebra ℚ R] [Algebra ℚ F] {d : ℚ} (i : R →ₐ[ℚ] F)
    (h : IsRationalTensorNorm L R d) : IsRationalTensorNorm L F d := by
  obtain ⟨z, hz⟩ := h
  refine ⟨Units.map (Algebra.TensorProduct.map i (AlgHom.id ℚ L)).toMonoidHom z, ?_⟩
  exact (norm_baseChange_naturality (Module.finBasis ℚ L) i z.val).trans
    ((congrArg i hz).trans (i.commutes d))

variable {T S : Type} [Field T] [Field S] [Algebra T S]

private theorem transport_factor [NumberField S] (σ : FirstKindInvolution ℚ S)
    {R F : Type} [CommRing R] [CommRing F] [Algebra ℚ R] [Algebra ℚ F]
    (i : R →ₐ[ℚ] F) (x y : S) (q : (R ⊗[ℚ] S)ˣ)
    (hq : (1 : R) ⊗ₜ[ℚ] x = (1 : R) ⊗ₜ[ℚ] y * (q.val * σ.baseChange R q.val)) :
    ∃ z : (F ⊗[ℚ] S)ˣ, (1 : F) ⊗ₜ[ℚ] y =
      (1 : F) ⊗ₜ[ℚ] x * σ.baseChange F z.val * z.val := by
  let j := Algebra.TensorProduct.map i (AlgHom.id ℚ S)
  have hj (t : R ⊗[ℚ] S) : j (σ.baseChange R t) = σ.baseChange F (j t) := by
    induction t using TensorProduct.inductionOn with
    | tmul r s => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have h : (1 : R) ⊗ₜ[ℚ] y = (1 : R) ⊗ₜ[ℚ] x * σ.baseChange R (↑q⁻¹) * (↑q⁻¹) := by
    rw [hq, mul_assoc ((1 : R) ⊗ₜ[ℚ] y) _ _, mul_assoc q.val,
      ← FirstKindInvolution.map_mul, Units.inv_mul, FirstKindInvolution.map_one,
      mul_one, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨Units.map j.toMonoidHom q⁻¹, ?_⟩
  have he := congrArg j h
  rw [map_mul, map_mul, hj] at he
  simp only [j, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at he
  exact he

open scoped Classical in
/-- Lift a finite family of fixed-field units modulo local quadratic norms, given
parity of the norm failures of their absolute norms in the auxiliary field. -/
theorem exists_prescribed_of_even [Algebra.IsQuadraticExtension ℚ L]
    [NumberField T] [NumberField S] [Algebra L S] [Algebra.IsQuadraticExtension T S]
    (σ : FirstKindInvolution ℚ S) (hT : ∀ t : T, σ (algebraMap T S t) = algebraMap T S t)
    (hL : ∃ l : L, σ (algebraMap L S l) ≠ algebraMap L S l)
    (u : Place ℚ → Tˣ) (H : Finset (Place ℚ)) (hH : ∀ v, v ∉ H → u v = 1)
    (h : Even (∑ v ∈ H, if IsRationalTensorNorm L (placeCompletion ℚ v)
      (Algebra.norm ℚ (u v).val) then 0 else 1 : ℕ)) :
    ∃ x : Tˣ, ∀ (v : Place ℚ) (F : Type) [CommRing F] [Algebra ℚ F],
      (placeCompletion ℚ v →ₐ[ℚ] F) → ∃ z : (F ⊗[ℚ] S)ˣ,
        (1 : F) ⊗ₜ[ℚ] algebraMap T S (u v).val =
          (1 : F) ⊗ₜ[ℚ] algebraMap T S x.val * σ.baseChange F z.val * z.val := by
  classical
  let : IsAbelianGalois ℚ L := quadratic_isAbelianGalois ℚ L
  let : IsAbelianGalois T S := quadratic_isAbelianGalois T S
  let τ : S ≃ₐ[T] S := {
    toFun := σ, invFun := σ, left_inv := σ.apply_apply, right_inv := σ.apply_apply
    map_mul' := fun a b => (σ.map_mul a b).trans (mul_comm _ _)
    map_add' := σ.map_add, commutes' := hT }
  obtain ⟨l, hl⟩ := hL
  have hτ : τ ≠ 1 := fun e => hl (DFunLike.congr_fun e _)
  have hc := (conjugation_unique T S τ hτ).symm
  let ρ : (S ≃ₐ[T] S) →* (L ≃ₐ[ℚ] L) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom ℚ)
  have hinj : Function.Injective ρ := (injective_iff_map_eq_one ρ).mpr (by
    intro s hs
    by_contra hs₁
    rw [conjugation_unique T S s hs₁, hc] at hs
    apply hl
    exact (AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) L l).symm.trans
      (congrArg (algebraMap L S) (DFunLike.congr_fun hs l)))
  let b (v : Place ℚ) := Units.map (algebraMap ℚ (placeCompletion ℚ v)).toMonoidHom
    (Units.map (Algebra.norm ℚ) (u v))
  have hb (v) (hv : v ∉ H) : b v = 1 := by simp [b, hH v hv]
  obtain ⟨d, hd⟩ := exists_scalar_tensorNorm_of_even L b H hb h
  let a (v : Place ℚ) := Units.map
    (Algebra.TensorProduct.includeRight : T →ₐ[ℚ] placeCompletion ℚ v ⊗[ℚ] T).toMonoidHom (u v)
  have ha : ∀ᶠ w : FinitePlace ℚ in cofinite, a (.inr w) = 1 := by
    filter_upwards [(H.finite_toSet.preimage (Sum.inr_injective.injOn)).eventually_cofinite_notMem]
      with w hw
    simp [a, hH _ hw]
  have hn (v : Place ℚ) : Algebra.norm (placeCompletion ℚ v) (a v).val = (b v).val := by
    change Algebra.norm (placeCompletion ℚ v) ((1 : placeCompletion ℚ v) ⊗ₜ[ℚ] (u v).val) =
      algebraMap ℚ _ (Algebra.norm ℚ (u v).val)
    rw [Algebra.norm_apply, ← Algebra.baseChange_lmul,
      LinearMap.det_baseChange, ← Algebra.norm_apply]
  obtain ⟨x, hx⟩ := prescribedTensorNormClasses ℚ L T S hinj d a ha (fun v => by
    rw [hn]; exact hd v)
  refine ⟨x, ?_⟩
  intro v F _ _ i
  obtain ⟨z, hz⟩ := hx v
  obtain ⟨q, hq⟩ := exists_norm_factor (K := T) σ (fun y => DFunLike.congr_fun hc y)
    (placeCompletion ℚ v) x.val (a v) z hz
  exact transport_factor σ i _ _ q hq


end Langlands.CentralSimple
