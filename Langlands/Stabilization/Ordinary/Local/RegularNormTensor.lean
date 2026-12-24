import Langlands.Stabilization.Ordinary.Local.RegularNormCharacters
import Langlands.Stabilization.Ordinary.Local.LocalTateTransport

/-! # Characters on invariant tensors and the norm of a cocharacter -/

open CategoryTheory Langlands.Tate Langlands.ClassFieldTheory.Local Filter Topology
open scoped MonoidalCategory

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v z

namespace TorusNorm

variable {K E : Type u} [Field K] [Field E] [Algebra K E]
  {G : Type u} [Group G] {m : (E ≃ₐ[K] E) →* G}
  {M D : Rep.{u} IntegralScalar.{u} G} {T : Type v} [AddCommGroup T]
  (q : Rep.res m M ≅ unitsRepresentation K E) (t : (M ⊗ D).ρ.invariants ≃+ T)

/-- Pair the lattice factor of a tensor with an integral linear form. -/
def pairTensor (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) :
    (M ⊗ D).V →ₗ[IntegralScalar.{u}] (unitsRepresentation K E).V :=
  (TensorProduct.rid IntegralScalar.{u} (unitsRepresentation K E).V).toLinearMap.comp
    (TensorProduct.map q.hom.hom.toLinearMap φ)

/-- The character on the group of points in invariant tensor coordinates. -/
def tensorCharacter (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) : T →+ Additive Eˣ :=
  (pairTensor q φ).toAddMonoidHom.comp
    ((M ⊗ D).ρ.invariants.subtype.toAddMonoidHom.comp t.symm.toAddMonoidHom)

/-- Norm of the pure tensor given by a cocharacter and an upper field unit. -/
def normPoint [Fintype G] (d : D) (x : Eˣ) : T :=
  t (normToInvariants (M ⊗ D) (TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V)
    (q.inv.hom (Additive.ofMul x)) d))

end TorusNorm

open TorusNorm

/-- Evaluation on norms and regularity for a finite family of nonzero forms. -/
def RegularNormTensorStatement : Prop :=
  ∀ (K E : Type u) [Field K] [Field E] [Algebra K E] [CharZero E]
    [TopologicalSpace K] [T1Space K] [NeBot (𝓝[≠] (0 : K))]
    [TopologicalSpace E] [T1Space E] [IsTopologicalRing E] [ContinuousInv₀ E]
    [ContinuousSMul K E] [Fintype (E ≃ₐ[K] E)]
    (G : Type u) [Group G] [Fintype G] (m : (E ≃ₐ[K] E) →* G), Function.Bijective m →
    ∀ (M D : Rep.{u} IntegralScalar.{u} G) (q : Rep.res m M ≅ unitsRepresentation K E)
      (T : Type v) [AddCommGroup T] (t : (M ⊗ D).ρ.invariants ≃+ T),
      (∀ (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (d : D) (x : Eˣ),
        tensorCharacter q t φ (normPoint q t d x) =
          Additive.ofMul (monomial (fun σ => (φ (D.ρ (m σ) d)).down) x)) ∧
      ∀ [TopologicalSpace T] [IsTopologicalAddGroup T] (ι : Type z) [Finite ι]
        (φ : ι → D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}),
        (∀ i, φ i ≠ 0) → (∀ i, Continuous (tensorCharacter q t (φ i))) →
        (∀ d : D, ContinuousAt (normPoint q t d) 1) →
        let U := regular (fun i => tensorCharacter q t (φ i))
        IsOpen U ∧ Dense U ∧ (∀ a ∈ U, -a ∈ U) ∧
          ∃ y : (M ⊗ D).V, t (normToInvariants (M ⊗ D) y) ∈ U

end Langlands.Stabilization.Ordinary.Local
