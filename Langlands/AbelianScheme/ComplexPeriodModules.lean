import Langlands.AbelianScheme.ComplexRationalPeriod
import Langlands.AbelianScheme.Tate.AdelicFramePrimeComparison
import Langlands.Algebra.CentralSimple.RegularModule
import Langlands.Shimura.PEL.ScalarExtensionTopology

/-! # Rational period modules of actual rational algebra actions -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Global Langlands.Shimura.PEL

variable (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End X)

set_option quotPrecheck false in
local notation "V" => (ℚ ⊗[ℤ] (u.obj X).periodLattice)
local notation "Af" => FiniteAdeles ℚ
local notation "P" => (fun _ : ℕ => True)
local notation "W" => Tate.RationalFull X complexTest
local notation "Tf" => (D ⊗[ℚ] Af)

/-- The rational period module for the original rational endomorphism action of `D`. -/
@[instance_reducible]
def periodModule : Module D V :=
  Module.compHom V (((u.rationalPeriodEndAction X).comp i).toRingHom)

theorem periodModule_smul (d : D) (v : V) :
    letI := u.periodModule i
    d • v = u.rationalPeriodMap (i d).asHom v := rfl

/-- The period action restricts to the original rational scalar action. -/
theorem periodModule_isScalarTower :
    letI := u.periodModule i
    IsScalarTower ℚ D V := by
  letI := u.periodModule i
  refine IsScalarTower.of_algebraMap_smul (fun q v => ?_)
  change ((u.rationalPeriodEndAction X).comp i) (algebraMap ℚ D q) v = q • v
  rw [AlgHom.commutes]
  rfl

variable (h : RationalProfiniteIntegerAdeleComparison)

/-- The finite-adelic period comparison respects the full tensor algebra
acting through the original rational endomorphisms. -/
def adelicPeriodModuleEquiv :
    letI := u.periodModule i
    letI := u.periodModule_isScalarTower i
    letI := scalarExtensionAlgebraModule D V Af
    Tate.AdelicFrame X h i (Af ⊗[ℚ] V) (𝟙 ComplexBase) := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  letI := scalarExtensionAlgebraModule D V Af
  letI := Tate.finiteAdeleAlgebraModule X complexTest P h i
  letI := Tate.finiteAdeleModule X complexTest P h
  let e := (u.obj X).adelicRationalPeriodEquiv h
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := fun a v => ?_ }
  change e (a • v) = a • e v
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | tmul d a =>
    change e ((d ⊗ₜ[ℚ] a : Tf) • v) = (d ⊗ₜ[ℚ] a : Tf) • e v
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, smul_add]
    | tmul r v =>
      rw [scalarExtensionAlgebraModule_tmul_smul, ← smul_eq_mul a r, ← TensorProduct.smul_tmul',
        map_smul]
      change a • e (r ⊗ₜ[ℚ] u.rationalPeriodMap (i d).asHom v) =
        Tate.finiteAdeleAlgebraAction X complexTest P h i
          (d ⊗ₜ[ℚ] a) (e (r ⊗ₜ[ℚ] v))
      rw [Tate.finiteAdeleAlgebraAction_tmul]
      have hn := u.adelicRationalPeriodEquiv_naturality h (i d).asHom (r ⊗ₜ[ℚ] v)
      rw [LinearMap.baseChange_tmul] at hn
      rw [← hn]
      exact (LinearMap.congr_fun (Tate.rationalEndAction_commute X complexTest P h (i d) a).eq _).symm

/-- A frame for the regular reference module determines an isomorphism
of the rational period module with the rational regular module. -/
def rationalRegularPeriodEquiv [Module.Finite ℚ D] [IsSimpleRing D] :
    letI := scalarExtensionAlgebraModule D D Af
    letI := u.periodModule i
    Tate.AdelicFrame X h i (Af ⊗[ℚ] D) (𝟙 ComplexBase) → (D ≃ₗ[D] V) := by
  letI := scalarExtensionAlgebraModule D D Af
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  letI := Tate.finiteAdeleAlgebraModule X complexTest P h i
  letI := Tate.finiteAdeleModule X complexTest P h
  intro eta
  let etaAf : (Af ⊗[ℚ] D) ≃ₗ[Af] W :=
    { eta.toEquiv with
      map_add' := eta.map_add
      map_smul' := fun a v => by
        have he := eta.map_smul ((1 : D) ⊗ₜ[ℚ] a) v
        rw [scalarExtensionAlgebraModule_one_tmul_smul] at he
        change eta (a • v) = Tate.finiteAdeleAlgebraAction X complexTest P h i
          ((1 : D) ⊗ₜ[ℚ] a) (eta v) at he
        simp only [Tate.finiteAdeleAlgebraAction_tmul, map_one, Module.End.one_apply] at he
        exact he }
  have : Nontrivial Af := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers ℚ)
    let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
      ⟨M, hM.isPrime,
        Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField (K := ℚ))⟩
    let ev : Af →+* v.adicCompletion ℚ := RestrictedProduct.evalRingHom _ v
    exact ev.domain_nontrivial
  exact Langlands.CentralSimple.regularModuleEquivOfBaseChange
    (etaAf.trans ((u.obj X).adelicRationalPeriodEquiv h).symm)

end Langlands.AbelianScheme.ComplexExponentialSystem
