import Langlands.Representation.RealReductive.CasimirElement
import Langlands.Representation.RealReductive.MinimalIwasawaAlgebra
import Mathlib.RingTheory.Flat.Basic

/-! # The trace form and covectors in Iwasawa coordinates -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

open private realSplitNilradical realSplitNilradical_isCompl from
  Langlands.Representation.RealReductive.MinimalIwasawaAlgebra

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

private def realTraceCovector (Y : R.lieAlgebra) : R.lieAlgebra →ₗ[ℝ] ℝ :=
  (involutionTraceForm R.dagger (Y : 𝔸)).comp R.lieAlgebra.toSubmodule.subtype

/-- The complex linear covector obtained by pairing with a real Lie algebra element. -/
def complexTraceCovector (Y : R.lieAlgebra) : R.complexLieAlgebra →ₗ[ℂ] ℂ :=
  ((Algebra.linearMap ℝ ℂ).comp (R.realTraceCovector Y)).liftBaseChange ℂ

theorem complexTraceCovector_tmul (Y X : R.lieAlgebra) (c : ℂ) :
    R.complexTraceCovector Y (c ⊗ₜ[ℝ] X) = c * (R.lieTraceForm Y X : ℂ) := by
  rw [complexTraceCovector, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
    Algebra.linearMap_apply, Complex.coe_algebraMap, smul_eq_mul]
  rfl

theorem complexTraceCovector_pairAdjoint (k : R.maximalCompact) (Y : R.lieAlgebra)
    (x : R.complexLieAlgebra) :
    R.complexTraceCovector (R.maximalCompactAdjoint k Y) (R.pairAdjoint k x) =
      R.complexTraceCovector Y x := by
  induction x using TensorProduct.inductionOn with
  | tmul c X =>
    rw [pairAdjoint_tmul, complexTraceCovector_tmul, complexTraceCovector_tmul,
      lieTraceForm_maximalCompactAdjoint]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem complexTraceCovector_kAlgebra {Y : R.lieAlgebra} (hY : Y ∈ R.pSpace)
    (x : R.kAlgebra) :
    R.complexTraceCovector Y (x : R.complexLieAlgebra) = 0 := by
  obtain ⟨z, hz⟩ := R.realKAlgebra.toSubmodule.toBaseChange_surjective ℂ x
  rw [← hz]
  change R.complexTraceCovector Y ((R.realKAlgebra.toSubmodule.subtype.baseChange ℂ) z) = 0
  clear hz x
  induction z using TensorProduct.inductionOn with
  | tmul c X =>
    rw [LinearMap.baseChange_tmul, complexTraceCovector_tmul, R.lieTraceForm_comm]
    change c * (R.lieTraceForm (X : R.lieAlgebra) Y : ℂ) = 0
    rw [R.lieTraceForm_eq_zero_of_mem X.property hY, Complex.ofReal_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

private theorem exists_traceRepresentative (f : R.lieAlgebra →ₗ[ℝ] ℝ)
    (hf : ∀ X ∈ R.realKAlgebra, f X = 0) :
    ∃ Y ∈ R.pSpace, ∀ X : R.lieAlgebra, R.lieTraceForm Y X = f X := by
  classical
  obtain ⟨n, b, _, hb, had⟩ := R.exists_adapted_orthonormal_basis
  let Y : R.lieAlgebra := ∑ i, f (b i) • b i
  refine ⟨Y, Submodule.sum_mem _ fun i _ => ?_, ?_⟩
  · rcases had i with ⟨_, hp⟩ | ⟨_, hk⟩
    · exact Submodule.smul_mem _ _ hp
    · rw [hf _ hk, zero_smul]
      exact Submodule.zero_mem _
  · have h : R.realTraceCovector Y = f := by
      apply b.ext
      intro i
      change R.lieTraceForm Y (b i) = f (b i)
      rw [R.lieTraceForm_comm, ← R.repr_eq_lieTraceForm hb]
      simp [Y, Finsupp.single_apply, Finset.sum_ite_eq']
    exact fun X => DFunLike.congr_fun h X

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem complexTraceCovector_nilradical (H : P.splitPart) (x : P.complexNilradical) :
    R.complexTraceCovector ⟨H, P.splitPart_le H.property⟩ (x : R.complexLieAlgebra) = 0 := by
  let N := P.nilradical.comap R.lieAlgebra.incl.toLinearMap
  obtain ⟨z, hz⟩ := N.toBaseChange_surjective ℂ x
  rw [← hz]
  change R.complexTraceCovector _ ((N.subtype.baseChange ℂ) z) = 0
  clear hz x
  induction z using TensorProduct.inductionOn with
  | tmul c X =>
    rw [LinearMap.baseChange_tmul, R.complexTraceCovector_tmul, R.lieTraceForm_comm]
    have h := P.involutionTraceForm_nilradical_leviLie X.property
      (P.splitPart_le_leviLie H.property)
    change involutionTraceForm R.dagger ((X : R.lieAlgebra) : 𝔸) H = 0 at h
    change c * ((involutionTraceForm R.dagger ((X : R.lieAlgebra) : 𝔸) H : ℝ) : ℂ) = 0
    rw [h, Complex.ofReal_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- In a basis of the complex Iwasawa subalgebra obtained by complexification,
each covector with real coordinates is the restriction of a trace covector
from the real dagger-fixed subspace. -/
theorem exists_iwasawaBasis_traceCovectors (hP : P.IsMinimal) :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) ℂ P.complexSplitNilradical),
      ∀ t : Fin r → ℝ, ∃ Y ∈ R.pSpace,
        (R.complexTraceCovector Y).comp P.complexSplitNilradical.toSubmodule.subtype =
          b.constr ℂ (fun i => (t i : ℂ)) := by
  let Q := (realSplitNilradical P).toSubmodule
  let r := Module.finrank ℝ Q
  let c : Module.Basis (Fin r) ℝ Q := Module.finBasis ℝ Q
  let e : ℂ ⊗[ℝ] Q ≃ₗ[ℂ] P.complexSplitNilradical := Submodule.toBaseChange.toLinearEquiv ℂ Q
  let b := (c.baseChange ℂ).map e
  refine ⟨r, b, fun t => ?_⟩
  let hQ : IsCompl Q R.realKAlgebra.toSubmodule := realSplitNilradical_isCompl P hP
  let f := (c.constr ℝ t).comp (Q.projectionOnto R.realKAlgebra.toSubmodule hQ)
  obtain ⟨Y, hY, htrace⟩ := R.exists_traceRepresentative f fun X hX => by
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_right hQ hX, map_zero]
  refine ⟨Y, hY, b.ext fun i => ?_⟩
  rw [Module.Basis.constr_basis, LinearMap.comp_apply]
  change R.complexTraceCovector Y ((e (c.baseChange ℂ i) : P.complexSplitNilradical) :
    R.complexLieAlgebra) = (t i : ℂ)
  rw [Module.Basis.baseChange_apply]
  change R.complexTraceCovector Y ((1 : ℂ) ⊗ₜ[ℝ] (c i : R.lieAlgebra)) = _
  rw [R.complexTraceCovector_tmul, one_mul, htrace]
  change ((c.constr ℝ t (Q.projectionOnto R.realKAlgebra.toSubmodule hQ
    (c i : R.lieAlgebra)) : ℝ) : ℂ) = (t i : ℂ)
  rw [Submodule.projectionOnto_apply_left, Module.Basis.constr_basis]

end ParabolicPair

end Langlands.RealReductive
