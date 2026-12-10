import Langlands.Algebra.ReducedNormCalculus
import Langlands.Global.SimilitudeRationalNormMultiplier
import Langlands.HarmonicAnalysis.UnitConjugation.LeftRegularAlgebraNorm

/-! # The norm-multiplier map near the identity over an ultrametric field -/

noncomputable section

set_option autoImplicit false

open Filter Module Topology
open scoped TensorProduct Topology

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.HarmonicAnalysis.UnitConjugation Langlands.ReducedNorm Langlands.Shimura
open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

universe u

variable (k F E B R : Type u) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Ring B] [Algebra k B] [Algebra F B] [Algebra E B] [IsScalarTower k F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

local notation "A" => R ⊗[k] B
local notation "S" => F ⊗[k] R
local notation "Z" => E ⊗[F] S
local notation "D" => Z ⊗[E] B

section Coefficients

variable [CommRing R] [Algebra k R]

private local instance fixedRightAlgebra : Algebra R S := Algebra.TensorProduct.rightAlgebra

private local instance centerRightAlgebra : Algebra S Z := Algebra.TensorProduct.rightAlgebra

private local instance centerAlgebra : Algebra R Z :=
  Algebra.compHom Z (algebraMap R S)

private local instance centerTower : IsScalarTower R S Z := IsScalarTower.of_algebraMap_eq' rfl

private def normTensorChart : A ≃+* D :=
  (tensorEquiv k F B R).toRingEquiv.trans (tensorEquiv F E B S).toRingEquiv

omit [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B] in
private theorem normTensorChart_tmul (r : R) (b : B) :
    normTensorChart k F E B R (r ⊗ₜ[k] b) =
      ((1 : E) ⊗ₜ[F] ((1 : F) ⊗ₜ[k] r)) ⊗ₜ[E] b := rfl

private local instance chartAlgebra : Algebra R D :=
  Algebra.compHom D (algebraMap R Z)

private local instance chartTower :
    @IsScalarTower R Z D (centerAlgebra k F E R).toSMul
      (inferInstance : Algebra Z D).toSMul (chartAlgebra k F E B R).toSMul :=
  IsScalarTower.of_algebraMap_eq' rfl

private def normTensorAlgEquiv : A ≃ₐ[R] D :=
  { toRingEquiv := normTensorChart k F E B R
    commutes' := fun r => normTensorChart_tmul k F E B R r 1 }

/-- The extended reduced trace in the center used by the restricted norm and multiplier. -/
def restrictedReducedTrace : A →ₗ[R] Z :=
  ((reducedTraceBaseChange E B Z).restrictScalars R).comp (normTensorAlgEquiv k F E B R).toLinearMap

@[simp]
theorem restrictedReducedTrace_tmul (r : R) (x : B) :
    restrictedReducedTrace k F E B R (r ⊗ₜ[k] x) =
      reducedTraceLinear E B x ⊗ₜ[F] ((1 : F) ⊗ₜ[k] r) := by
  change reducedTraceBaseChange E B Z (normTensorChart k F E B R (r ⊗ₜ[k] x)) = _
  rw [normTensorChart_tmul, reducedTraceBaseChange_tmul]
  change ((1 : E) ⊗ₜ[F] ((1 : F) ⊗ₜ[k] r)) * (reducedTraceLinear E B x ⊗ₜ[F] (1 : S)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- The restricted norm coordinate is the reduced norm evaluated in the tensor chart. -/
theorem restrictedNormMultiplierMap_norm_val
    (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
    (h : ∀ a : B, σ a = τ a)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (g : (σ.baseChange R).similitudes) :
    ((restrictedNormMultiplierMap R σ τ h hτ g).1.1 : Z) =
      reducedNorm E B Z (normTensorChart k F E B R (g.1.1 : A)) := rfl

end Coefficients

section Local

attribute [local instance] fixedRightAlgebra centerRightAlgebra centerAlgebra
  centerTower chartAlgebra chartTower

private theorem eventually_exp_eq_one_iff {L C : Type*}
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L]
    [NormedRing C] [NormedAlgebra L C] [CompleteSpace C] [IsUltrametricDist C] :
    ∀ᶠ z : C in 𝓝 0, NormedSpace.exp z = 1 ↔ z = 0 := by
  have hchart : SmallExponentialSubalgebraStatement L C := smallExponentialSubalgebra
  obtain ⟨ε, hε, hsmall⟩ := hchart
  obtain ⟨e, he⟩ := (hsmall ε hε le_rfl).2 ⊤ (by simp)
  filter_upwards [Metric.closedBall_mem_nhds (0 : C) hε] with z hz
  refine ⟨fun h => ?_, fun h => h ▸ NormedSpace.exp_zero⟩
  let x : ↥(Metric.closedBall (0 : C) ε ∩ ((⊤ : Subalgebra L C) : Set C)) :=
    ⟨z, hz, by simp⟩
  let y : ↥(Metric.closedBall (0 : C) ε ∩ ((⊤ : Subalgebra L C) : Set C)) :=
    ⟨0, Metric.mem_closedBall_self hε.le, by simp⟩
  have hxy : e x = e y := by
    apply Subtype.ext
    rw [he, he]
    change NormedSpace.exp z - 1 = NormedSpace.exp (0 : C) - 1
    rw [h, NormedSpace.exp_zero]
  exact congrArg Subtype.val (e.injective hxy)

variable [NontriviallyNormedField R] [CharZero R] [CompleteSpace R] [IsUltrametricDist R]
  [Algebra k R] [FiniteDimensional k B] [FiniteDimensional k F]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [TopologicalSpace (R ⊗[k] B)] [IsModuleTopology R (R ⊗[k] B)]

/-- In the left regular exponential chart over an ultrametric field, the reduced
norm coordinate equals one precisely on the kernel of the extended reduced trace. -/
theorem eventually_restrictedNormMultiplierMap_norm_exp_eq_one_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R A)
    {p : ℕ} (hp : p ≠ 0) (hpn : ‖(p : R)‖ < 1)
    (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
    (h : ∀ a : B, σ a = τ a)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a)) :
    letI := leftRegularNormedRing b
    ∀ᶠ x in 𝓝 (0 : A), ∀ g : (σ.baseChange R).similitudes,
      (g.1.1 : A) = NormedSpace.exp x →
        (((restrictedNormMultiplierMap R σ τ h hτ g).1.1 : Z) = 1 ↔
          restrictedReducedTrace k F E B R x = 0) := by
  let : NormedRing A := leftRegularNormedRing b
  let : NormedAlgebra R A := leftRegularNormedAlgebra b
  let : Module.Finite R S :=
    Module.Finite.equiv (Algebra.TensorProduct.commRight k R F).toLinearEquiv
  let : Module.Finite S Z :=
    Module.Finite.equiv (Algebra.TensorProduct.commRight F S E).toLinearEquiv
  let : Module.Finite R Z := Module.Finite.trans S Z
  let : Algebra R D := chartAlgebra k F E B R
  let : Module R D := @Algebra.toModule R D _ _ (chartAlgebra k F E B R)
  let e := normTensorAlgEquiv k F E B R
  let : Module.Finite R D := Module.Finite.equiv e.toLinearEquiv
  let : TopologicalSpace Z := moduleTopology R Z
  let : IsModuleTopology R Z := ⟨rfl⟩
  let : TopologicalSpace D := moduleTopology R D
  let : IsModuleTopology R D := ⟨rfl⟩
  let bZ := finBasis R Z
  let bD := b.map e.toLinearEquiv
  let : NormedCommRing Z := { leftRegularNormedRing bZ, (inferInstance : CommRing Z) with }
  let : NormedAlgebra R Z := leftRegularNormedAlgebra bZ
  let : NormedRing D := leftRegularNormedRing bD
  let : NormedAlgebra R D := leftRegularNormedAlgebra bD
  let : IsUltrametricDist Z := leftRegularNormedRing_ultrametric bZ
  let : IsUltrametricDist D := leftRegularNormedRing_ultrametric bD
  let : CompleteSpace Z := FiniteDimensional.complete R Z
  let : CompleteSpace D := FiniteDimensional.complete R D
  have hec : Continuous e := e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have he : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [map_zero] using hec.tendsto 0
  have hnorm := he.eventually
    (reducedNorm_exp_eventually E B R Z (AlgEquiv.refl : D ≃ₐ[Z] D) hp hpn)
  have htrace : Tendsto (restrictedReducedTrace k F E B R) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using
      (restrictedReducedTrace k F E B R).continuous_of_finiteDimensional.tendsto 0
  have hone := htrace.eventually (eventually_exp_eq_one_iff (L := R) (C := Z))
  have heexp (x : A) : e (NormedSpace.exp x) = NormedSpace.exp (e x) := by
    have heClosed : IsClosedEmbedding e :=
      e.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding
    change e.toAlgHom (NormedSpace.exp x) = NormedSpace.exp (e.toAlgHom x)
    simpa only [map_sub, map_one, sub_left_inj] using
      map_exp_sub_one_of_closedEmbedding e.toAlgHom heClosed x
  filter_upwards [hnorm, hone] with x hx h1
  intro g hg
  rw [restrictedNormMultiplierMap_norm_val, hg]
  change reducedNorm E B Z (e (NormedSpace.exp x)) = 1 ↔ _
  rw [heexp]
  change reducedNorm E B Z (NormedSpace.exp (e x)) =
    NormedSpace.exp (restrictedReducedTrace k F E B R x) at hx
  rw [hx]
  exact h1

end Local

end Langlands.CentralSimple.UnitaryPoints
