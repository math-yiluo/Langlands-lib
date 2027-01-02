import Langlands.ClassFieldTheory.Local.Artin.ArtinLift
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.Weil.Local.Assembly
import Mathlib.FieldTheory.SeparableClosure
import Langlands.GroupTheory.ExtensionPushout

/-! # Equivariant arithmetic reciprocity on a finite Weil kernel -/

universe v

namespace Langlands.ClassFieldTheory.Local.Artin

open Weil.Local.SepClosed GroupExtensionPushout

/-- Arithmetic finite symbols of the projection of a Weil element fixing the splitting field. -/
def IsArithmeticKernel (F K : Type) [Field F] [Field K] [ValuativeRel F] [ValuativeRel K]
    [TopologicalSpace F] [TopologicalSpace K] [IsNonarchimedeanLocalField F]
    [IsNonarchimedeanLocalField K] [Algebra F K] (Ω : Type v) [Field Ω] [Algebra F Ω]
    [Algebra K Ω] [IsScalarTower F K Ω] [IsSepClosure F Ω] [IsSepClosed Ω] (q : localWeilGroup F Ω →* Gal(K/F))
    (r : q.ker → Kˣ) : Prop :=
  ∀ n : q.ker, ∃ σ : Gal(Ω/K), (∀ z, σ z = localProjection F Ω n.val z) ∧
    IsArithmeticArtinLift K Ω (r n) σ

/-- Arithmetic reciprocity realizes the kernel abelianization, with conjugation
and degree for the actual finite Weil quotient. -/
def WeilKernelStatement : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [ValuativeRel F] [ValuativeRel K]
    [TopologicalSpace F] [TopologicalSpace K] [IsNonarchimedeanLocalField F]
    [IsNonarchimedeanLocalField K] [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [IsGalois F K] (Ω : Type v) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F K Ω] [IsSepClosure F Ω] [IsSepClosed Ω],
    Continuous (algebraMap F K) → ∀ q : localWeilGroup F Ω →* Gal(K/F),
    (∀ w, q w = (localProjection F Ω w).restrictNormal K) →
    ∃ r : q.ker →ₜ* Kˣ, IsArithmeticKernel F K Ω q r ∧ Function.Surjective r ∧ IsOpenMap r ∧
      r.toMonoidHom.ker = (commutator q.ker).topologicalClosure ∧
      (∀ w n, r (conjugateKernel q w n) = q w • r n) ∧
      (∀ n : q.ker, localDegreeInt F Ω n.val =
        -(localResidueDegree F K : ℤ) * normalizedUnitOrder K (.ofMul (r n))) ∧
      ∀ s : q.ker → Kˣ, IsArithmeticKernel F K Ω q s → s = r

end Langlands.ClassFieldTheory.Local.Artin
