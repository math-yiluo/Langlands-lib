import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation
import Langlands.Galois.Local.SeparableUnramifiedCompletionFrobenius

/-! The integral comparison between adic and normed unramified completions. -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel

universe u

/-- Compatibility of the canonical valuations, for the induced map of integer rings. -/
scoped instance completedHasExtension (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    (valuation F).HasExtension (valuation (CompletedField F)) := by
  constructor
  intro x y
  change valuation F x ≤ valuation F y ↔
    valuation (CompletedField F) (algebraMap F (CompletedField F) x) ≤
      valuation (CompletedField F) (algebraMap F (CompletedField F) y)
  simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

/-- The original unramified integers inside the completed field. -/
def fixedIntegerToField (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : fixedFieldIntegers F →+* CompletedField F :=
  UniformSpace.Completion.coeRingHom.comp
    ((fixedFieldEquiv F).symm.toRingHom.comp
      (algebraMap (fixedFieldIntegers F) (inertiaFixedField F)))

/-- The two completed integer rings agree uniquely over the original integers,
and the comparison intertwines all unramified Galois automorphisms. -/
def CompletedIntegersStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let L := CompletedField F
    let i := algebraMap (fixedFieldIntegers F) (Integers F)
    let j := algebraMap ↥𝒪[L] L
    ∃ e : Integers F ≃ₐ[𝒪[F]] ↥𝒪[L],
      (∀ x, j (e (i x)) = fixedIntegerToField F x) ∧
      (∀ (σ : Gal(inertiaFixedField F/F)) (y : Integers F),
        j (e (integerAut F σ y)) = completedFieldAut F σ (j (e y))) ∧
      ∀ e' : Integers F ≃ₐ[𝒪[F]] ↥𝒪[L],
        (∀ x, j (e' (i x)) = fixedIntegerToField F x) → e' = e

end Langlands.LocalGalois.Separable.UnramifiedCompletion
