import Langlands.Global.Arithmetic.CyclicNormKernelCharacterAtPlaceProof
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor

/-! # The norm-kernel character in the coordinates of the prescribed local extension -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

universe uK uL u v

/-- The norm-kernel Hecke character can be prescribed by a circle-valued character
on the local base field whose kernel is the determinant-norm image from the given
local extension. The completed tensor product isomorphism must carry the base-field
inclusion to the specified one. -/
def CyclicInductionFibreNormCharacterStatement : Prop :=
  ∀ (K : Type uK) (L : Type uL) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (d : ℕ), IsCyclicAlgebra σ d →
    ∀ (p : FinitePlace K) (w : FinitePlacesAbove L p), (∀ q : FinitePlacesAbove L p, q = w) →
    ∀ (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
      (φ : p.adicCompletion K ≃+* F) (ψ : p.adicCompletion K ⊗[K] L ≃+* E),
      (∀ a : p.adicCompletion K, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
    ∀ κ : Fˣ →* Circle, κ.ker = LocalClassField.normSubgroup F E →
      ∃ η : HeckeCharacter K, η.HasNormKernel L ∧
        ∀ a : (p.adicCompletion K)ˣ, η.finiteComponent p a = Circle.toUnits (κ (Units.map φ a))

theorem cyclicInductionFibreNormCharacter :
    CyclicInductionFibreNormCharacterStatement.{uK, uL, u, v} := by
  intro K L _ _ _ _ _ σ d hσ p w hw F E _ _ _ _ φ ψ hψ κ hκ
  obtain ⟨hgal, hgen⟩ := hσ.isGalois_and_zpowers
  let : IsGalois K L := hgal
  let : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, eq_top_iff.mpr (fun g _ => hgen g)⟩
  let A := p.adicCompletion K
  let B := A ⊗[K] L
  let character : Aˣ →* ℂˣ := Circle.toUnits.comp (κ.comp (Units.map φ))
  have halg : (algebraMap F E).comp φ.toRingHom = ψ.toRingHom.comp (algebraMap A B) := by
    ext a
    exact (hψ a).symm
  have hnorm (x : Bˣ) :
      Units.map φ (Units.map (Algebra.norm A) x) =
        LocalClassField.normUnits F E (Units.map ψ x) := by
    apply Units.ext
    exact (congrArg φ (Algebra.norm_eq_of_equiv_equiv φ ψ halg (x : B))).trans
      (φ.apply_symm_apply _)
  have hker : character.ker = (Units.map (Algebra.norm A : B →* A)).range := by
    ext a
    have hmem : a ∈ character.ker ↔ Units.map φ a ∈ LocalClassField.normSubgroup F E := by
      rw [← hκ, MonoidHom.mem_ker, MonoidHom.mem_ker]
      constructor
      · intro h
        apply Subtype.ext
        exact congrArg (fun z : ℂˣ => (z : ℂ)) h
      · intro h
        change Circle.toUnits (κ (Units.map φ a)) = 1
        rw [h, map_one]
    rw [hmem]
    constructor
    · rintro ⟨y, hy⟩
      let x : Bˣ := Units.map ψ.symm y
      have hx : Units.map ψ x = y := (Units.mapEquiv ψ.toMulEquiv).apply_symm_apply y
      refine ⟨x, (Units.mapEquiv φ.toMulEquiv).injective ?_⟩
      exact (hnorm x).trans ((congrArg (LocalClassField.normUnits F E) hx).trans hy)
    · rintro ⟨x, rfl⟩
      exact ⟨Units.map ψ x, (hnorm x).symm⟩
  exact HeckeCharacter.cyclicNormKernelCharacterAtPlace K L p
    (fun q q' => (hw q).trans (hw q').symm) character hker

end Langlands.BaseChange
