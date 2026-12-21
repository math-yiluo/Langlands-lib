import Langlands.Endoscopy.Weighted.ScalarPrimitive
import Langlands.Endoscopy.Weighted.ScalarLevi

/-! # Integrality of the extended local Levi datum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

namespace ScalarPinning
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : GaloisPinningData F E G)

/-- The pinned vector viewed as a tangent point of the original group. -/
def rootTangent (a : P.base.support) : Additive (lieKernel G E) :=
  Lie.kernelBaseChangeLinearEquiv F E G E (P.pinning.rootVector a)

variable (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L] [Algebra.IsAlgebraic E L]
  [LocallyOfFiniteType G.X.hom]

theorem rootTangent_extension (a : P.base.support) :
    Lie.kernelBaseChangeLinearEquiv F K G L
      (rootTangent (extend K L P) (simple K L P a)) =
      lieKernelMapLinear G ((Algebra.ofId E L).restrictScalars F) (rootTangent P a) := by
  rw [rootTangent, rootVector, kernel_extendVector]
  rfl

/-- The same tangent comparison after mapping to an ambient group. -/
theorem rootTangent_target {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (i : G ⟶ H) (a : P.base.support) :
    Lie.kernelBaseChangeLinearEquiv F K H L
      (Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map i) L
        (rootTangent (extend K L P) (simple K L P a))) =
      lieKernelMapLinear H ((Algebra.ofId E L).restrictScalars F)
        (Lie.targetMapLinear i E (rootTangent P a)) := by
  rw [Lie.kernelBaseChangeLinearEquiv_target, rootTangent_extension]
  exact congrArg Additive.ofMul (lieKernelMap_target i ((Algebra.ofId E L).restrictScalars F)
    (rootTangent P a).toMul).symm

end ScalarPinning

namespace LocalLevi
open ScalarPinning

private theorem integral_of_vectors {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient k Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} (C : LocalLevi π ρ S)
    (T : IntegralLeviTorus C.B C.i C.P.inclusion) (hB : IsReductive C.B.group)
    (hQ : ∀ a, LocalModel.Primitive C.B (rootTangent C.Q a))
    (hP : ∀ a, LocalModel.Primitive C.B
      (Lie.targetMapLinear C.i (SeparableClosure k) (rootTangent C.P a))) : C.Integral where
  torus := T.special hB
  ambient := hQ
  levi := hP

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum} {S : Set D.I}
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
  {ρ : Γ →* D.datum.Aut} (C : LocalLevi π ρ S)
  [Algebra F (SeparableClosure K)] [Algebra (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F K (SeparableClosure K)]
  [Algebra.IsAlgebraic (SeparableClosure F) (SeparableClosure K)]
  [Algebra.IsAlgebraic F K] [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]

local notation "E" => SeparableClosure F
local notation "L" => SeparableClosure K

section Vectors
variable (hC : C.Integral)
    (hj : Function.Surjective (algebraMap (SeparableClosure F) (SeparableClosure K)))
    (hv : ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation K (SeparableClosure K)
        (algebraMap (SeparableClosure F) (SeparableClosure K) x) ↔
      0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) x)
include hC hj hv
omit [Algebra.IsAlgebraic F K]

private theorem ambient_primitive (a : (extend K L C.Q).base.support) :
    LocalModel.Primitive (C.B.baseChange ↥𝒪[K] K) (rootTangent (extend K L C.Q) a) := by
  obtain ⟨b, rfl⟩ := (simple K L C.Q).surjective a
  exact LocalModel.primitive_baseChange C.B ((Algebra.ofId E L).restrictScalars F)
    hj hv C.smooth (rootTangent_extension C.Q K L b) (hC.ambient b)

private theorem levi_primitive (a : (extend K L C.P).base.support) :
    LocalModel.Primitive (C.B.baseChange ↥𝒪[K] K)
      (Lie.targetMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).map C.i) L
        (rootTangent (extend K L C.P) a)) := by
  obtain ⟨b, rfl⟩ := (simple K L C.P).surjective a
  exact LocalModel.primitive_baseChange C.B ((Algebra.ofId E L).restrictScalars F)
    hj hv C.smooth (rootTangent_target C.P K L C.i b) (hC.levi b)

end Vectors

/-- Under an identification of separable closures preserving and reflecting
integrality, the extended local Levi datum is integral. -/
theorem scalarExtension_integral (hC : C.Integral)
    (hπ : ∀ τ : Gal(L/K), ∃ σ : Gal(E/F),
      (∀ x, τ (algebraMap E L x) = algebraMap E L (σ x)) ∧ π'.proj τ = π.proj σ)
    (hj : Function.Surjective (algebraMap E L))
    (hv : ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation K L (algebraMap E L x) ↔
      0 ≤ LocalField.algebraicExtensionAddValuation F E x) :
    (C.scalarExtension hC hπ).Integral := by
  obtain ⟨T⟩ := C.integralLeviTorus hC
  exact integral_of_vectors (C.scalarExtension hC hπ) (T.baseChange K) (C.reductive_baseChange K)
    (ambient_primitive C hC hj hv) (levi_primitive C hC hj hv)

end LocalLevi
end Langlands.Endoscopy.Weighted
