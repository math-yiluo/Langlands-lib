import Langlands.ClassFieldTheory.Local.NormExistenceOrder

/-! # Embeddings from reverse inclusion of local norm groups -/

namespace Langlands.ClassFieldTheory.Local

open Langlands.LocalClassField

universe u v w

/-- Finite abelian extensions of a p-adic field need not be given inside a common field.
If every norm from `M` is a norm from `L`, then `L` embeds in `M` over the base. -/
noncomputable def algHomOfNormSubgroupLE {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : Type v) (M : Type w) [Field L] [Field M] [Algebra F.Carrier L] [Algebra F.Carrier M]
    [FiniteDimensional F.Carrier L] [FiniteDimensional F.Carrier M]
    [IsAbelianGalois F.Carrier L] [IsAbelianGalois F.Carrier M]
    (h : normSubgroup F.Carrier M ≤ normSubgroup F.Carrier L) :
    L →ₐ[F.Carrier] M := by
  let i : L →ₐ[F.Carrier] AlgebraicClosure F.Carrier := IsAlgClosed.lift
  let j : M →ₐ[F.Carrier] AlgebraicClosure F.Carrier := IsAlgClosed.lift
  let e : L ≃ₐ[F.Carrier] i.fieldRange := AlgEquiv.ofInjectiveField i
  let f : M ≃ₐ[F.Carrier] j.fieldRange := AlgEquiv.ofInjectiveField j
  let : FiniteDimensional F.Carrier i.fieldRange := e.toLinearEquiv.finiteDimensional
  let : FiniteDimensional F.Carrier j.fieldRange := f.toLinearEquiv.finiteDimensional
  let : IsAbelianGalois F.Carrier i.fieldRange := IsAbelianGalois.of_algHom e.symm.toAlgHom
  let : IsAbelianGalois F.Carrier j.fieldRange := IsAbelianGalois.of_algHom f.symm.toAlgHom
  rw [normSubgroup_eq_of_baseAlgEquiv F.Carrier M j.fieldRange f,
    normSubgroup_eq_of_baseAlgEquiv F.Carrier L i.fieldRange e] at h
  have hle := (finiteAbelian_le_iff_normSubgroup_le F (AlgebraicClosure F.Carrier)
    i.fieldRange j.fieldRange).mpr h
  exact f.symm.toAlgHom.comp ((IntermediateField.inclusion hle).comp e.toAlgHom)

end Langlands.ClassFieldTheory.Local
