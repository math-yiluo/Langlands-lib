import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusProof

/-! # A maximal subfield stable under a unitary involution -/

noncomputable section

open NumberField Langlands.GroupScheme.Quaternionic
open scoped TensorProduct

set_option autoImplicit false

universe u

namespace Langlands.CentralSimple

open Langlands.GroupScheme.SU3Root UnitaryPoints

variable {F E B : Type u} [Field F] [NumberField F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]

/-- A maximal subfield with involution extending the quadratic conjugation,
embedded in the algebra with involution. -/
structure UnitaryMaximalSubfield (τ : FirstKindInvolution F B) where
  carrier : Type u
  [field : Field carrier]
  [algebra : Algebra E carrier]
  [baseAlgebra : Algebra F carrier]
  [tower : IsScalarTower F E carrier]
  [finite : FiniteDimensional E carrier]
  involution : FirstKindInvolution F carrier
  involution_algebraMap : ∀ e : E, involution (algebraMap E carrier e) =
    algebraMap E carrier (conjugation F E e)
  finrank_sq : Module.finrank E B = Module.finrank E carrier ^ 2
  embedding : carrier →ₐ[E] B
  intertwines : ∀ x, embedding (involution x) = τ (embedding x)

attribute [instance] UnitaryMaximalSubfield.field UnitaryMaximalSubfield.algebra
  UnitaryMaximalSubfield.baseAlgebra UnitaryMaximalSubfield.tower UnitaryMaximalSubfield.finite

/-- A unitary involution on a central simple algebra over a quadratic
extension of number fields admits a stable maximal subfield. -/
theorem nonempty_unitaryMaximalSubfield
    [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
    (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e)) :
    Nonempty (UnitaryMaximalSubfield (E := E) τ) := by
  have hlocal (v : Langlands.Global.Place F) :
      ∃ x : (Langlands.Global.placeCompletion F v ⊗[F] B)ˣ,
        x ∈ unitaryPoints τ (Langlands.Global.placeCompletion F v) ∧
          (relativeNorm F E B (Langlands.Global.placeCompletion F v) x :
             E ⊗[F] Langlands.Global.placeCompletion F v) = (1 : E) ⊗ₜ[F] 1 := by
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [map_one]
    rfl
  obtain ⟨P, _, _, _, _, _, σ, hσ, hdim, _, hloc⟩ :=
    numberFieldUnitaryNormTorus F E B τ hτ 1 hlocal
  obtain ⟨φ, hφ⟩ := numberFieldUnitaryEmbedding F E B P τ σ hτ hσ hdim hloc
  exact ⟨{ carrier := P
           involution := σ
           involution_algebraMap := hσ
           finrank_sq := hdim
           embedding := φ
           intertwines := hφ }⟩

end Langlands.CentralSimple
