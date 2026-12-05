import Langlands.Representation.Smooth.Factorization.CyclicExtractionProof
import Langlands.Representation.Smooth.Factorization.HeckeCommutativeFactorization
import Langlands.Shimura.LevelHeckeScalarExtension
import Mathlib.RingTheory.Finiteness.Descent

/-! # Transport to a rational model of a similitude finite part -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands

open Cohomology (baseChangeRepresentation baseChangeRepresentation_apply_tmul)

variable {K Ω G V : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [Group G] [AddCommGroup V] [Module K V]

variable [TopologicalSpace G] in
/-- Admissibility descends along a field extension. -/
theorem isAdmissible_of_baseChangeRepresentation (π : Representation K G V)
    (hπ : IsAdmissible (baseChangeRepresentation Ω π)) : IsAdmissible π := by
  obtain ⟨l, hl⟩ := HeckeFactorization.exists_retraction (K := K) (k := Ω)
  have hs : IsSmooth π := by
    intro v
    obtain ⟨H, hH⟩ := hπ.1 ((1 : Ω) ⊗ₜ[K] v)
    refine ⟨H, ?_⟩
    change ∀ g : H, π (g : G) v = v
    intro g
    have hg := hH g
    change baseChangeRepresentation Ω π (g : G) ((1 : Ω) ⊗ₜ[K] v) =
      (1 : Ω) ⊗ₜ[K] v at hg
    rw [baseChangeRepresentation_apply_tmul] at hg
    simpa only [HeckeFactorization.descent_one_tmul hl] using
      congrArg (HeckeFactorization.descent l) hg
  refine ⟨hs, fun H => ?_⟩
  have := hπ.2 H
  have := Module.Finite.equiv (Shimura.LevelHecke.fixedVectorsBaseChangeEquiv Ω π hs
    H.toSubgroup).symm
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat Ω

namespace Shimura.HarrisClozel

variable {Vf : Type*} [AddCommGroup Vf] [Module ℂ Vf] [Algebra K ℂ]

variable [TopologicalSpace G] in
/-- An equivariant complex model gives admissibility over the field of definition and
irreducibility after complexification. -/
theorem admissible_and_irreducible_of_complexModel (π : Representation K G V)
    (πf : Representation ℂ G Vf)
    (e : ℂ ⊗[K] V ≃ₗ[ℂ] Vf)
    (he : ∀ g, e.toLinearMap ∘ₗ (π g).baseChange ℂ = πf g ∘ₗ e.toLinearMap)
    (hi : πf.IsIrreducible) (ha : IsAdmissible πf) :
    IsAdmissible π ∧ (baseChangeRepresentation ℂ π).IsIrreducible := by
  let E : (baseChangeRepresentation ℂ π).Equiv πf := Representation.Equiv.mk e he
  exact ⟨isAdmissible_of_baseChangeRepresentation π (isAdmissible_of_equiv E.symm ha),
    CyclicExtraction.irreducible_of_equiv E.symm hi⟩

/-- Precompose an intertwiner on the restricted complex model with the restriction of the
equivalence from the complexification of the rational representation. -/
def intertwinerOfComplexModel {H T : Type*} [Group H]
    [AddCommGroup T] [Module ℂ T] {ι : H →* G}
    {π : Representation K G V} {πf : Representation ℂ G Vf}
    (e : ℂ ⊗[K] V ≃ₗ[ℂ] Vf)
    (he : ∀ g, e.toLinearMap ∘ₗ (π g).baseChange ℂ = πf g ∘ₗ e.toLinearMap)
    {τ : Representation ℂ H T}
    (R : Representation.IntertwiningMap (πf.comp ι) τ) :
    Representation.IntertwiningMap ((baseChangeRepresentation ℂ π).comp ι) τ :=
  let E : Representation.Equiv ((baseChangeRepresentation ℂ π).comp ι) (πf.comp ι) :=
    Representation.Equiv.mk e (fun h => he (ι h))
  R.comp E.toIntertwiningMap

/-- Transport along an equivariant complex model preserves nonzero intertwiners. -/
theorem intertwinerOfComplexModel_ne_zero {H T : Type*} [Group H]
    [AddCommGroup T] [Module ℂ T] {ι : H →* G}
    {π : Representation K G V} {πf : Representation ℂ G Vf}
    (e : ℂ ⊗[K] V ≃ₗ[ℂ] Vf)
    (he : ∀ g, e.toLinearMap ∘ₗ (π g).baseChange ℂ = πf g ∘ₗ e.toLinearMap)
    {τ : Representation ℂ H T}
    (R : Representation.IntertwiningMap (πf.comp ι) τ) (hR : R ≠ 0) :
    intertwinerOfComplexModel e he R ≠ 0 := by
  intro hz
  apply hR
  ext v
  obtain ⟨x, rfl⟩ := e.surjective v
  exact DFunLike.congr_fun hz x

end Shimura.HarrisClozel
end Langlands
