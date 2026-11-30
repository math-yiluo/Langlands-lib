import Langlands.Global.HeckeNormPower
import Langlands.Global.HeckeCharacterTransport
import Langlands.Global.AdeleGaloisAction
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof

/-!
# Galois invariance of the idelic norm and of its complex powers

For a finite extension of number fields `E/F` and `σ ∈ Aut(E/F)`, the arithmetic transport
`ideleEquiv σ` of the ideles of `E` preserves the normalized idelic norm
(`full_ideleEquiv_algEquiv`), so every complex power `‖·‖^s` of the norm is invariant under
pullback along `σ`: `HeckeCharacter.comap σ (normPower E s) = normPower E s`
(`HeckeCharacter.comap_normPower_algEquiv`). The fields `F` and `E` may lie in different
universes: the Galois action of `Langlands.Global.AdeleGalois` is applied over the bottom
intermediate field of `E/F`, which lies in the universe of `E` and is fixed by `σ`.
-/

noncomputable section

universe u

namespace Langlands.Global

open NumberField AdelicFunctoriality

variable {F : Type*} {E : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]

/-- The Galois action on the adeles agrees with the arithmetic transport of adeles. -/
theorem AdeleGalois.ringEquiv_eq_adeleEquiv {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (σ : L ≃ₐ[K] L) :
    AdeleGalois.ringEquiv K L σ = adeleEquiv σ.toRingEquiv := by
  apply RingEquiv.ext
  intro x
  obtain ⟨t, rfl⟩ := (numberFieldAdeleTensorEquiv K L).surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
      rw [AdeleGalois.ringEquiv_tensor, numberFieldAdeleTensorEquiv_tmul,
        numberFieldAdeleTensorEquiv_tmul, map_mul, adeleEquiv_diagonal,
        Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof.adeleEquiv_adeleInclusion]
      rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-- An automorphism of `E/F`, viewed over the bottom intermediate field. -/
def algEquivBot (σ : E ≃ₐ[F] E) : E ≃ₐ[(⊥ : IntermediateField F E)] E :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2
    change σ (x : E) = (x : E)
    rw [← hy, AlgEquiv.commutes]

/-- **Galois invariance of the idelic norm.** -/
theorem full_ideleEquiv_algEquiv (σ : E ≃ₐ[F] E) (x : Ideles E) :
    IdeleAbsoluteValue.full E (ideleEquiv σ.toRingEquiv x) = IdeleAbsoluteValue.full E x := by
  have h : ideleEquiv σ.toRingEquiv x = AdeleGalois.idelesMap (algEquivBot σ) x := by
    apply Units.ext
    rw [ideleEquiv_val, AdeleGalois.idelesMap_val, AdeleGalois.ringEquiv_eq_adeleEquiv]
    rfl
  rw [h, AdeleGalois.full_idelesMap]

/-- **Galois invariance of complex powers of the norm.** -/
theorem HeckeCharacter.comap_normPower_algEquiv (σ : E ≃ₐ[F] E) (s : ℂ) :
    HeckeCharacter.comap σ.toRingEquiv (HeckeCharacter.normPower E s) =
      HeckeCharacter.normPower E s := by
  apply ContinuousMonoidHom.ext
  intro c
  refine Quotient.inductionOn c fun x => ?_
  apply Units.ext
  change (HeckeCharacter.normPower E s (ideleClassEquiv σ.toRingEquiv
      (ideleClassMap E x)) : ℂ) =
    (HeckeCharacter.normPower E s (ideleClassMap E x) : ℂ)
  rw [HeckeCharacter.normPower_apply, HeckeCharacter.normPower_apply]
  congr 4
  have hmk : ideleClassEquiv σ.toRingEquiv (ideleClassMap E x) =
      ideleClassMap E (ideleEquiv σ.toRingEquiv x) := rfl
  rw [hmk, IdeleAbsoluteValue.ideleClass_class, IdeleAbsoluteValue.ideleClass_class,
    full_ideleEquiv_algEquiv]

end Langlands.Global
