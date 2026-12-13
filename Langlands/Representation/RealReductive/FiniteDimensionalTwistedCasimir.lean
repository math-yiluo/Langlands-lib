import Langlands.Representation.Exponents.CentralDecompositionAlgebra
import Langlands.Representation.RealReductive.CasimirFormQuadraticInvariant
import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction
import Langlands.Representation.RealReductive.HarishChandraClosure
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotientProof
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.KoszulKMatrix
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport

/-! # A twist-stable eigenspace of the Casimir -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {B : R.CasimirForm} {N : ℕ}
  {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
  (τ : R.SmoothKAutomorphism) (D : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra)
  (hExp : ∀ X, τ.toMulEquiv (R.exp X) = R.exp (D X))
  (hBD : ∀ X Z, B.form (D X) (D Z) = B.form X Z)
  (hAdapted : B.IsAdaptedBasis Y s)
  (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
  (θF : F.Space →L[ℂ] F.Space)
  (hθF : ∀ g, θF ∘L F.action g = F.action (τ.toMulEquiv g) ∘L θF)

local notation "V" => harishChandraSpace R F.toFrechet
local notation "dF" => harishChandraLieAction R F.toFrechet
local notation "Ω" => R.casimir Y s
local notation "C" => UniversalEnvelopingAlgebra.lift ℂ dF Ω

include hExp hBD hAdapted hθF in
private theorem twistedCasimir_commute :
    R.harishChandraRestrict F θF.toLinearMap * C = C * R.harishChandraRestrict F θF.toLinearMap := by
  let T := R.harishChandraRestrict F θF.toLinearMap
  let Q : R.lieAlgebra →ₗ[ℝ] Module.End ℂ V :=
    ((dF).toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)
  have hQ (X : R.lieAlgebra) : T * Q X = Q (D X) * T := by
    have h := R.harishChandraRestrict_mul_dF (isHarishChandraModuleOf_harishChandra R F.toFrechet)
      τ D.toLinearMap hExp θF hθF ((1 : ℂ) ⊗ₜ[ℝ] X)
    rw [LinearMap.baseChange_tmul] at h
    exact h
  have hC : C = ∑ i, s i • (Q (Y i) * Q (Y i)) := by
    rw [R.lift_casimir]
    exact Finset.sum_congr rfl fun i _ => IsScalarTower.algebraMap_smul ℂ (s i) (Q (Y i) * Q (Y i))
  change T * C = C * T
  rw [hC]
  conv_rhs => rw [← hAdapted.quadratic_invariant D hBD Q]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hQ, mul_assoc, hQ, mul_assoc]

include hExp hBD hAdapted hθF in
/-- A nonzero finite-dimensional coefficient has a nonzero invariant subspace preserved by
its twist on which the Casimir acts by a scalar. -/
theorem exists_twistedCasimir_subspace [Nontrivial F.Space]
    (hY : InfinitesimalBound.IsAdapted Y s) (hΩ : Ω ∈ R.envelopingCenter) :
    ∃ (S : Submodule ℂ F.Space) (hS : ∀ g x, x ∈ S → F.action g x ∈ S),
      S ≠ ⊥ ∧ (∀ x, x ∈ S → θF x ∈ S) ∧
      let P := F.invariantSubspace S hS
      ∃ z : ℂ, UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R P.toFrechet) Ω =
        algebraMap ℂ (Module.End ℂ (harishChandraSpace R P.toFrechet)) z := by
  let e := R.finiteDimensionalHarishChandraEquiv F
  let : Nontrivial V := e.symm.injective.nontrivial
  let : FiniteDimensional ℂ V := FiniteDimensional.of_injective e.toLinearMap e.injective
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue C
  let U := Module.End.eigenspace C z
  have hF := isHarishChandraModuleOf_harishChandra R F.toFrechet
  have hK (k : R.maximalCompact) (x : V) (hx : x ∈ U) : harishChandraKAction R F.toFrechet k x ∈ U := by
    let : NormedAddCommGroup F.toFrechet.Space := inferInstanceAs (NormedAddCommGroup F.Space)
    let : InnerProductSpace ℂ F.toFrechet.Space := inferInstanceAs (InnerProductSpace ℂ F.Space)
    have h := InfinitesimalBound.casimirOp_commute 
      (ρ := harishChandraKAction R F.toFrechet) (π := dF) hY hF.2.2.2.2.2 k x
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [R.lift_casimir] at hx ⊢
    exact h.symm.trans ((congrArg (harishChandraKAction R F.toFrechet k) hx).trans (map_smul _ _ _))
  have hX (X : R.complexLieAlgebra) (x : V) (hx : x ∈ U) : dF X x ∈ U := by
    have h := congrArg (UniversalEnvelopingAlgebra.lift ℂ dF)
      (Subalgebra.mem_center_iff.mp hΩ (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] at h
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← Module.End.mul_apply, ← h, Module.End.mul_apply, hx, map_smul]
  have hadm : IsAdmissibleLC F.action R.maximalCompact := fun _ _ _ => inferInstance
  let S := U.map e.toLinearMap
  have hClosed : IsClosed (S : Set F.Space) := S.closed_of_finiteDimensional
  have hS := topologicalClosure_map_invariant hadm hF U hK hX
  change ∀ g x, x ∈ S.topologicalClosure → F.action g x ∈ S.topologicalClosure at hS
  rw [hClosed.submodule_topologicalClosure_eq] at hS
  refine ⟨S, hS, fun h => hz ((Submodule.map_eq_bot_iff (e := e)).mp h), ?_, z, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨R.harishChandraRestrict F θF.toLinearMap x, ?_, rfl⟩
    change x ∈ U at hx
    change R.harishChandraRestrict F θF.toLinearMap x ∈ U
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← Module.End.mul_apply, ← twistedCasimir_commute τ D hExp hBD hAdapted F θF hθF,
      Module.End.mul_apply, hx, map_smul]
  · obtain ⟨j, hj, hjinj, -, -, hjX⟩ := harishChandraInvariantSubspace R F S hS hadm
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, he⟩ := (x.val : S).property
    have hyj : j x = y := Subtype.ext ((hj x).trans he.symm)
    apply hjinj
    rw [lift_apply_map_of_intertwines _ _ j hjX, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, hyj]
    exact Module.End.mem_eigenspace_iff.mp hy

private theorem character_of_scalar_image {A T : Type*} [CommRing A] [Algebra ℂ A]
    [Ring T] [Nontrivial T] [Algebra ℂ T] [FiniteDimensional ℂ T]
    (f : A →ₐ[ℂ] T) (a : A) (z : ℂ) (ha : f a = algebraMap ℂ T z) :
    ∃ χ : A →ₐ[ℂ] ℂ, χ a = z := by
  let I := RingHom.ker f
  let g : A ⧸ I →ₐ[ℂ] T := Ideal.kerLiftAlg f
  have hg : Function.Injective g := Ideal.kerLiftAlg_injective f
  have : Nontrivial (A ⧸ I) := g.toRingHom.domain_nontrivial
  have : FiniteDimensional ℂ (A ⧸ I) := FiniteDimensional.of_injective g.toLinearMap hg
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := A ⧸ I)
  obtain ⟨ψ, -⟩ := Langlands.CentralDecomposition.exists_algHom_ker_eq (K := ℂ) m
  have he : Ideal.Quotient.mkₐ ℂ I a = algebraMap ℂ (A ⧸ I) z := by
    apply hg
    rw [g.commutes]
    exact ha
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ ℂ I), ?_⟩
  rw [AlgHom.comp_apply, he, ψ.commutes]
  rfl

/-- A scalar Casimir on a nonzero finite-dimensional coefficient is the value of some
central character, even when the rest of the centre acts nonscalarly. -/
theorem exists_character_of_scalarCasimir [Nontrivial F.Space]
    (hΩ : Ω ∈ R.envelopingCenter) (z : ℂ) (hz : C = algebraMap ℂ (Module.End ℂ V) z) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, χ ⟨Ω, hΩ⟩ = z := by
  let e := R.finiteDimensionalHarishChandraEquiv F
  let : Nontrivial V := e.symm.injective.nontrivial
  let : FiniteDimensional ℂ V := FiniteDimensional.of_injective e.toLinearMap e.injective
  let : CommRing R.envelopingCenter := inferInstanceAs
    (CommRing (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)))
  exact character_of_scalar_image ((UniversalEnvelopingAlgebra.lift ℂ dF).comp
    R.envelopingCenter.val) ⟨Ω, hΩ⟩ z hz

end Langlands.RealReductive
