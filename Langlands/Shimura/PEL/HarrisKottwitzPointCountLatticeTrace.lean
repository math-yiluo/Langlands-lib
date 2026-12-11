import Langlands.Cohomology.DivisibleSystem.PowerReductionRefinement
import Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement
import Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The trace of the torsion reductions of a Harris coefficient lattice -/

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Coefficients.AdicSystem
open Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {R : Type} [CommRing R] [IsLocalRing R]

local notation "I" => IsLocalRing.maximalIdeal R

private def successor : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone Nat.succ from fun _ _ h => Nat.succ_le_succ h).functor.op

private instance : successor.Initial :=
  Langlands.Cohomology.PowerReductionRefinement.initial_of_le_reindex
    (fun _ _ h => Nat.succ_le_succ h) Nat.le_succ

/-- The endomorphism induced by a coefficient map on all positive-power reductions. -/
def successorReductionEndomorphism {M : ModuleCat.{0} R} (f : M ⟶ M) :
    successorReductionSystem M ⟶ successorReductionSystem M :=
  Functor.whiskerLeft successor ((Langlands.Coefficients.AdicSystem.functor I).map f)

private def positivePowerLimitCone (M : ModuleCat.{0} R) [IsAdicComplete I M] :
    LimitCone (successorReductionSystem M) where
  cone := (quotientCone I M).whisker successor
  isLimit := (Functor.Initial.isLimitWhiskerEquiv successor (quotientCone I M)).symm
    ((completionConeIsLimit I M).ofIsoLimit
      (Cone.ext (AdicCompletion.ofLinearEquiv I M).toModuleIso (fun _ => rfl)).symm)

variable (K : Type) [Field K] [Algebra R K]

/-- The rational trace on a positive-power reduction system of a complete module
is the trace of the original map extended to the coefficient field. -/
theorem lambdaTrace_successorReduction {M : ModuleCat.{0} R} [IsAdicComplete I M]
    (f : M ⟶ M) :
    lambdaTrace K (successorReductionEndomorphism f) =
      LinearMap.trace K (K ⊗[R] M) (f.hom.baseChange K) := by
  let t := positivePowerLimitCone M
  let e : limit (successorReductionSystem M) ≅ M := limit.isoLimitCone t
  let u := successorReductionEndomorphism f
  have hl : f ≫ e.inv = e.inv ≫ limMap u := by
    apply limit.hom_ext
    intro r
    rw [Category.assoc, limit.isoLimitCone_inv_π, Category.assoc, limMap_π,
      ← Category.assoc, limit.isoLimitCone_inv_π]
    exact (quotientMap I (r.unop + 1)).naturality f
  let eK := e.symm.toLinearEquiv.baseChange R K
  have hk := congrArg (fun z => z.hom.baseChange K) hl
  simp only [ModuleCat.hom_comp, LinearMap.baseChange_comp] at hk
  have hc : eK.conj (f.hom.baseChange K) = (limMap u).hom.baseChange K := by
    apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun hk (eK.symm x)
    change eK (f.hom.baseChange K (eK.symm x)) =
      (limMap u).hom.baseChange K (eK (eK.symm x)) at hx
    simpa only [LinearEquiv.conj_apply_apply, eK.apply_symm_apply] using hx
  change LinearMap.trace K _ ((limMap u).hom.baseChange K) = _
  rw [← hc, LinearMap.trace_conj']

section Lattice

variable [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K]
  {V : Type} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  (Λ : Submodule R V) [Λ.IsLattice K]

private theorem trace_lattice_baseChange (f : Λ →ₗ[R] Λ) (F : V →ₗ[K] V)
    (hF : ∀ x : Λ, (f x : V) = F x) :
    LinearMap.trace K (K ⊗[R] Λ) (f.baseChange K) = LinearMap.trace K V F := by
  let b := Module.Free.chooseBasis R Λ
  let e := (b.baseChange K).equiv (b.extendOfIsLattice K) (Equiv.refl _)
  have he (x : Λ) : e (1 ⊗ₜ[R] x) = (x : V) := by
    let l := (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R K Λ 1)
    have h : l = Λ.subtype := by
      apply b.ext
      intro i
      change e (1 ⊗ₜ[R] b i) = (b i : V)
      rw [← Module.Basis.baseChange_apply]
      simp only [e, Module.Basis.equiv_apply, Equiv.refl_apply,
        Module.Basis.extendOfIsLattice_apply]
    exact DFunLike.congr_fun h x
  have hc : e.conj (f.baseChange K) = F := by
    apply (b.extendOfIsLattice K).ext
    intro i
    have hi : e (1 ⊗ₜ[R] b i) = b.extendOfIsLattice K i :=
      (he (b i)).trans (Module.Basis.extendOfIsLattice_apply K b i).symm
    rw [← hi, LinearEquiv.conj_apply_apply, e.symm_apply_apply,
      LinearMap.baseChange_tmul, he, he, hF]
  exact (LinearMap.trace_conj' _ e).symm.trans (congrArg (LinearMap.trace K V) hc)

/-- If the evaluated torsion operator is the reduction of a lattice map, then the
local trace is the trace of its extension to the ambient representation. -/
theorem lambdaTrace_eq_of_latticeEvaluation [IsAdicComplete I Λ] {D : ℕᵒᵖ ⥤ ModuleCat.{0} R}
    (u : D ⟶ D) (e : D ≅ successorReductionSystem (ModuleCat.of R Λ))
    (f : Λ →ₗ[R] Λ) (F : V →ₗ[K] V) (hF : ∀ x : Λ, (f x : V) = F x)
    (he : ∀ r, u.app r ≫ e.hom.app r =
      e.hom.app r ≫ (powerReduction I (r.unop + 1)).map (ModuleCat.ofHom f)) :
    lambdaTrace K u = LinearMap.trace K V F := by
  let f' := ModuleCat.ofHom f
  have h : u ≫ e.hom = e.hom ≫ successorReductionEndomorphism f' :=
    NatTrans.ext (funext he)
  rw [lambdaTrace]
  exact (trace_baseChange_limMap_eq_of_intertwines K e u _ h).trans
    ((lambdaTrace_successorReduction K f').trans (trace_lattice_baseChange K Λ f F hF))

end Lattice

end Langlands.Shimura.PEL.KottwitzPointCount
