import Langlands.Shimura.Unitary.KottwitzEtaleCoordinates
import Langlands.BaseChange.CyclicAlgebraBaseChange

/-! # The common scalar algebra after extension to a local factor -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000

open NumberField Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified KottwitzDual

attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

/-- A field-valued evaluation on a finite product factors through a single component. -/
theorem exists_component_evaluation {I : Type*} [Finite I] {B : I → Type*} [∀ i, CommRing (B i)]
    {T : Type*} [Field T] (f : (∀ i, B i) →+* T) :
    ∃ (i : I) (g : B i →+* T), ∀ x, f x = g (x i) := by
  classical
  let := Fintype.ofFinite I
  let e (i : I) : ∀ i, B i := Pi.single i 1
  have he : ∑ i, e i = 1 := Finset.univ_sum_single 1
  have h : ∃ i, f (e i) ≠ 0 := by
    by_contra! h
    have hh := congrArg f he
    simp only [map_sum, map_one, h, Finset.sum_const_zero, zero_ne_one] at hh
  obtain ⟨i,hi⟩ := h
  let q := Pi.evalRingHom B i
  have hq : Function.Surjective q := fun b => ⟨Pi.single i b, Pi.single_eq_same i _⟩
  have hk : RingHom.ker q ≤ RingHom.ker f := by
    intro x hx
    have hx' : x i = 0 := hx
    have h0 : e i * x = 0 := by
      funext j
      by_cases hj : j = i
      · subst j; simp [hx']
      simp [e, hj]
    exact (mul_eq_zero.mp (show f (e i) * f x = 0 by rw [← map_mul, h0, map_zero])).resolve_left hi
  exact ⟨i, RingHom.liftOfSurjective q hq ⟨f,hk⟩, fun x =>
    (RingHom.liftOfSurjective_comp_apply q hq ⟨f,hk⟩ x).symm⟩

variable {p l : ℕ} [Fact p.Prime]

theorem InertiaFixed.pi {I : Type*} [Finite I] {B : I → Type*} [∀ i, CommRing (B i)]
    [∀ i, Algebra (BaseField p) (B i)] (h : ∀ i, InertiaFixed p (B i)) :
    InertiaFixed p (∀ i, B i) := by
  intro e γ hγ x
  obtain ⟨i,g,hg⟩ := exists_component_evaluation e.toRingHom
  let f : B i →ₐ[BaseField p] PadicAlgCl p :=
    { toRingHom := g
      commutes' := fun a => (hg (algebraMap (BaseField p) (∀ i, B i) a)).symm.trans (e.commutes a) }
  change γ (e.toRingHom x) = e.toRingHom x
  rw [hg]
  exact h i f γ hγ (x i)

namespace FrobeniusExtension

universe u v
variable (D : FrobeniusExtension.{v} p l) {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [Algebra (BaseField p) F]
    [Module.Finite (BaseField p) F] [IsModuleTopology (BaseField p) F] (hF : InertiaFixed p F)

local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
local instance (G : PadicField.{v} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

local notation "L" => D.scalarCoordinates.L
local notation "R" => F ⊗[BaseField p] (L)

local instance scalarModule : Module.Finite (BaseField p) (L) := D.scalarGenerator_cyclic.1

theorem scalar_inertia : InertiaFixed p (L) :=
  (InertiaFixed.extension D).of_surjective D.scalarEquiv.symm.toAlgHom D.scalarEquiv.symm.surjective

omit [CharZero F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [Module.Finite (BaseField p) F] [IsModuleTopology (BaseField p) F] in
theorem tensor_cyclic : IsCyclicAlgebra (tensorFactorAut F D.scalarGenerator) l :=
  cyclicAlgebraBaseChange _ _ _ _ _ D.scalarGenerator_cyclic

local instance tensorReduced : IsReduced (R) := (D.tensor_cyclic (F := F)).2.2.1
local instance tensorArtinian : IsArtinianRing (R) := IsArtinianRing.of_finite (BaseField p) _

/-- The extension of a local multiplier field by the common cyclic algebra. -/
abbrev relativeScalars (hF : InertiaFixed p F) : UnramifiedEtaleCoordinates.{max u v, max u v} F :=
  ChartFactors.scalar F (hF.tensor D.scalar_inertia)

/-- Tensor coordinates on the extended multiplier field. -/
def relativeTensor (hF : InertiaFixed p F) : (R) ≃ₐ[F] (D.relativeScalars hF).L :=
  ChartFactors.scalarEquiv F (hF.tensor D.scalar_inertia)

/-- Frobenius on the tensor product transported to its field factors. -/
def relativeGenerator (hF : InertiaFixed p F) :
    (D.relativeScalars hF).L ≃ₐ[F] (D.relativeScalars hF).L :=
  transportGenerator (RingEquiv.refl F) (D.relativeTensor hF).toRingEquiv
    (D.relativeTensor hF).commutes (tensorFactorAut F D.scalarGenerator)

theorem relativeGenerator_cyclic : IsCyclicAlgebra (D.relativeGenerator hF) l := by
  have : Module.Finite F (D.relativeScalars hF).L := (D.relativeTensor hF).toLinearEquiv.finiteDimensional
  exact isCyclicAlgebra_transportGenerator (RingEquiv.refl F) (D.relativeTensor hF).toRingEquiv
    (D.relativeTensor hF).commutes D.tensor_cyclic

theorem relativeGenerator_tmul (a : F) (s : L) :
    D.relativeGenerator hF (D.relativeTensor hF (a ⊗ₜ[BaseField p] s)) =
      D.relativeTensor hF (a ⊗ₜ[BaseField p] D.scalarGenerator s) := by
  change D.relativeTensor hF (tensorFactorAut F D.scalarGenerator
    ((D.relativeTensor hF).symm (D.relativeTensor hF _))) = _
  rw [AlgEquiv.symm_apply_apply, tensorFactorAut_tmul]

end FrobeniusExtension
end Langlands.Shimura.KottwitzLocal
