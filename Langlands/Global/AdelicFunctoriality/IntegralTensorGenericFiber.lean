import Langlands.Global.AdelicFunctoriality.IntegralModelFieldTensor
import Langlands.Global.AdelicFunctoriality.IntegralTensorEquiv

/-! # The generic fibre of the completed coefficient algebra -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Global.AdelicFunctoriality.IntegralTensor

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (p : HeightOneSpectrum (𝓞 K))

local notation "Rₚ" => p.adicCompletionIntegers K
local notation "Kₚ" => p.adicCompletion K
local notation "Sₚ" L:max => Rₚ ⊗[𝓞 K] (𝓞 L)

/-- Localizing the completed coefficient algebra at the lower field gives
the product of the upper completed fields. -/
def genericFiberEquiv :
    Sₚ L ⊗[Rₚ] Kₚ ≃+* (∀ q : FinitePlacesAbove L p, q.1.adicCompletion L) :=
  (Algebra.TensorProduct.comm Rₚ (Sₚ L) Kₚ).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange (𝓞 K) Rₚ Kₚ Kₚ (𝓞 L)).trans
      (IntegralModelFieldTensor.tensorEquiv p)).toRingEquiv

/-- On integral coefficients the generic fibre comparison is the original
integral tensor comparison followed by the inclusions into the fields. -/
theorem genericFiberEquiv_includeLeft (s : Rₚ ⊗[𝓞 K] (𝓞 L))
    (q : FinitePlacesAbove L p) :
    genericFiberEquiv (L := L) p (Algebra.TensorProduct.includeLeftRingHom (R := Rₚ) s) q =
      (tensorEquiv p s q : q.1.adicCompletion L) := by
  induction s with
  | tmul a b =>
    change (IntegralModelFieldTensor.tensorEquiv p)
      ((Algebra.TensorProduct.cancelBaseChange (𝓞 K) Rₚ Kₚ Kₚ (𝓞 L))
        ((1 : Kₚ) ⊗ₜ[Rₚ] (a ⊗ₜ[𝓞 K] b))) q = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one,
      IntegralModelFieldTensor.tensorEquiv_tmul, tensorEquiv_tmul]
    rfl
  | add s t hs ht =>
    simp only [map_add, Pi.add_apply, hs, ht, AddMemClass.coe_add]

/-- The image of the completed coefficient algebra is the product of the upper
valuation rings, read inside the product of fields. -/
theorem mem_range_includeLeft_iff (z : (Rₚ ⊗[𝓞 K] (𝓞 L)) ⊗[Rₚ] Kₚ) :
    z ∈ Set.range (Algebra.TensorProduct.includeLeftRingHom (R := Rₚ) :
      Sₚ L →+* Sₚ L ⊗[Rₚ] Kₚ) ↔
      ∀ q : FinitePlacesAbove L p, genericFiberEquiv p z q ∈ q.1.adicCompletionIntegers L := by
  constructor
  · rintro ⟨s, rfl⟩ q
    rw [genericFiberEquiv_includeLeft]
    exact (tensorEquiv p s q).property
  · intro hz
    let b (q : FinitePlacesAbove L p) : q.1.adicCompletionIntegers L :=
      ⟨genericFiberEquiv p z q, hz q⟩
    obtain ⟨s, hs⟩ := (tensorEquiv p).surjective b
    refine ⟨s, (genericFiberEquiv p).injective ?_⟩
    funext q
    rw [genericFiberEquiv_includeLeft, hs]

end Langlands.Global.AdelicFunctoriality.IntegralTensor
