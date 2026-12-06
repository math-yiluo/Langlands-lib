import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Basic.Complex.Basic

/-! # Fixed coordinates in a split dual torus of a field extension -/

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open IntermediateField

variable {F P Ω : Type*} [Field F] [Field P] [Field Ω] [Algebra F P] [Algebra F Ω]

/-- The scalar coordinates in the split dual of the restriction of scalars
from the maximal subfield. -/
def dualTorusScalar : ℂˣ →* ((P →ₐ[F] Ω) → ℂˣ) where
  toFun z _ := z
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem exists_algEquiv_comp_eq [FiniteDimensional F P] [Algebra.IsSeparable F P]
    [Normal F Ω] (η θ : P →ₐ[F] Ω) :
    ∃ s : Ω ≃ₐ[F] Ω, s.toAlgHom.comp η = θ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F P
  have hroot : IsConjRoot F (θ x) (η x) :=
    (minpoly.algHom_eq θ θ.injective x).trans (minpoly.algHom_eq η η.injective x).symm
  obtain ⟨s, hs⟩ := hroot.exists_algEquiv
  have hrestrict :
      (s.toAlgHom.comp η).comp (adjoin F {x}).val = θ.comp (adjoin F {x}).val := by
    apply adjoin_algHom_ext F
    intro y hy
    change s (η y) = θ y
    rwa [Set.mem_singleton_iff.mp hy]
  refine ⟨s, AlgHom.ext fun y => ?_⟩
  have hy : y ∈ adjoin F ({x} : Set P) := by
    rw [hx]
    trivial
  exact DFunLike.congr_fun hrestrict ⟨y, hy⟩

/-- In the split coordinates indexed by embeddings of a finite separable
field, invariance under the splitting-field automorphisms forces a scalar. -/
theorem mem_range_dualTorusScalar_iff [FiniteDimensional F P] [Algebra.IsSeparable F P]
    [Normal F Ω] (η : P →ₐ[F] Ω) (t : (P →ₐ[F] Ω) → ℂˣ) :
    t ∈ Set.range (dualTorusScalar (F := F) (P := P) (Ω := Ω)) ↔
      ∀ (s : Ω ≃ₐ[F] Ω) (θ : P →ₐ[F] Ω), t (s.toAlgHom.comp θ) = t θ := by
  constructor
  · rintro ⟨z, rfl⟩ s θ
    rfl
  · intro ht
    refine ⟨t η, funext fun θ => ?_⟩
    obtain ⟨s, rfl⟩ := exists_algEquiv_comp_eq η θ
    exact (ht s η).symm

end Langlands.Shimura.KottwitzGlobal
