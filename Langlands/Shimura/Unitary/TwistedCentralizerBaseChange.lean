import Langlands.Shimura.Unitary.CentralExchangeTwisted
import Mathlib.RingTheory.Flat.Equalizer

/-! # Twisted centralizer subalgebras under base change -/

noncomputable section

open TensorProduct

namespace Langlands.Shimura

variable {k : Type*} [Field k] {C : Type*} [Ring C] [Algebra k C]
variable (T : Type*) [CommRing T] [Algebra k T]

/-- The base change `id_T ⊗ Φ` of an algebra automorphism, as a `T`-algebra automorphism of
`T ⊗[k] C`. -/
def baseChangeAlgEquiv (Φ : C ≃ₐ[k] C) : T ⊗[k] C ≃ₐ[T] T ⊗[k] C :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) Φ

theorem baseChangeAlgEquiv_tmul (Φ : C ≃ₐ[k] C) (t : T) (c : C) :
    baseChangeAlgEquiv T Φ (t ⊗ₜ c) = t ⊗ₜ Φ c :=
  rfl

/-- The inclusion `T ⊗ (twisted centralizer of u) → T ⊗ C`. -/
def twistedCentralizerBaseChangeHom (Φ : C ≃ₐ[k] C) (u : C) :
    T ⊗[k] twistedCentralizerSubalgebra Φ u →ₐ[T] T ⊗[k] C :=
  Algebra.TensorProduct.map (AlgHom.id T T) (twistedCentralizerSubalgebra Φ u).val

theorem twistedCentralizerBaseChangeHom_tmul (Φ : C ≃ₐ[k] C) (u : C) (t : T)
    (s : twistedCentralizerSubalgebra Φ u) :
    twistedCentralizerBaseChangeHom T Φ u (t ⊗ₜ s) = t ⊗ₜ (s : C) :=
  rfl

theorem twistedCentralizerBaseChangeHom_injective (Φ : C ≃ₐ[k] C) (u : C) :
    Function.Injective (twistedCentralizerBaseChangeHom T Φ u) :=
  Module.Flat.lTensor_preserves_injective_linearMap
    (twistedCentralizerSubalgebra Φ u).val.toLinearMap Subtype.val_injective

/-- The `k`-linear maps `v ↦ u Φ(v)` and `v ↦ v u`, whose equalizer is the twisted centralizer. -/
def twistedCentralizerLeft (Φ : C ≃ₐ[k] C) (u : C) : C →ₗ[k] C :=
  LinearMap.mulLeft k u ∘ₗ Φ.toLinearMap

theorem lTensor_twistedCentralizerLeft_apply (Φ : C ≃ₐ[k] C) (u : C) (v : T ⊗[k] C) :
    TensorProduct.AlgebraTensorModule.lTensor T T (twistedCentralizerLeft Φ u) v =
      (1 ⊗ₜ u) * baseChangeAlgEquiv T Φ v := by
  induction v using TensorProduct.inductionOn with
  | tmul t c =>
    simp [twistedCentralizerLeft, baseChangeAlgEquiv_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add y z hy hz => rw [map_add, map_add, mul_add, hy, hz]

theorem lTensor_mulRight_apply (u : C) (v : T ⊗[k] C) :
    TensorProduct.AlgebraTensorModule.lTensor T T (LinearMap.mulRight k u) v = v * (1 ⊗ₜ u) := by
  induction v using TensorProduct.inductionOn with
  | tmul t c => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add y z hy hz => rw [map_add, add_mul, hy, hz]

theorem range_twistedCentralizerBaseChangeHom (Φ : C ≃ₐ[k] C) (u : C) :
    (twistedCentralizerBaseChangeHom T Φ u).range =
      twistedCentralizerSubalgebra (baseChangeAlgEquiv T Φ) (1 ⊗ₜ u) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    change twistedCentralizerBaseChangeHom T Φ u y ∈ _
    induction y using TensorProduct.inductionOn with
    | tmul t s =>
      rw [twistedCentralizerBaseChangeHom_tmul, mem_twistedCentralizerSubalgebra,
        baseChangeAlgEquiv_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        (mem_twistedCentralizerSubalgebra Φ u s).1 s.2]
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
  · intro v hv
    have hv' : v ∈ LinearMap.eqLocus
        (TensorProduct.AlgebraTensorModule.lTensor T T (twistedCentralizerLeft Φ u))
        (TensorProduct.AlgebraTensorModule.lTensor T T (LinearMap.mulRight k u)) := by
      change _ = _
      rw [lTensor_twistedCentralizerLeft_apply, lTensor_mulRight_apply]
      exact (mem_twistedCentralizerSubalgebra _ _ _).1 hv
    rw [Module.Flat.eqLocus_lTensor_eq] at hv'
    obtain ⟨y, rfl⟩ := hv'
    exact ⟨y, rfl⟩

/-- **Twisted centralizers commute with base change.** For a field `k`, an automorphism `Φ`
of a `k`-algebra `C`, an element `u` and a commutative `k`-algebra `T`, the base change of the
twisted centralizer subalgebra of `u` is the twisted centralizer subalgebra of `1 ⊗ u` for
`id_T ⊗ Φ`. -/
def twistedCentralizerBaseChangeEquiv (Φ : C ≃ₐ[k] C) (u : C) :
    T ⊗[k] twistedCentralizerSubalgebra Φ u ≃ₐ[T]
      twistedCentralizerSubalgebra (baseChangeAlgEquiv T Φ) (1 ⊗ₜ u) :=
  (AlgEquiv.ofInjective _ (twistedCentralizerBaseChangeHom_injective T Φ u)).trans
    (Subalgebra.equivOfEq _ _ (range_twistedCentralizerBaseChangeHom T Φ u))

theorem twistedCentralizerBaseChangeEquiv_apply (Φ : C ≃ₐ[k] C) (u : C)
    (y : T ⊗[k] twistedCentralizerSubalgebra Φ u) :
    (twistedCentralizerBaseChangeEquiv T Φ u y : T ⊗[k] C) =
      twistedCentralizerBaseChangeHom T Φ u y :=
  rfl

end Langlands.Shimura
