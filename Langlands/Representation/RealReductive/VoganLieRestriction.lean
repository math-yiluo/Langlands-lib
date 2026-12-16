import Langlands.Representation.RealReductive.VoganLieEvaluation
import Langlands.Representation.RealReductive.VoganLieCentral

/-! # Central character restrictions from covariance -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}
local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)

/-- `u` agrees with a central element `z` on all right translates of
every scalar covariant for `A` and `χ`. -/
def ActsAsCentral (A : LieSubalgebra ℂ L) (χ : Module.Dual ℂ L) (u : U) (z : Z) : Prop :=
  ∀ f : Module.Dual ℂ U, (∀ x ∈ A, ∀ y, f (ι ℂ x * y) = χ x * f y) →
    ∀ y, f (u * y) = f (z.val * y)

theorem ActsAsCentral.scalar (c : ℂ) :
    ActsAsCentral A χ (algebraMap ℂ U c) (algebraMap ℂ Z c) := by
  intro f hf y
  rfl

theorem ActsAsCentral.add {u v : U} {z z' : Z} (h : ActsAsCentral A χ u z)
    (h' : ActsAsCentral A χ v z') : ActsAsCentral A χ (u + v) (z + z') := by
  intro f hf y
  rw [Subalgebra.coe_add,add_mul,add_mul,map_add,map_add,h f hf,h' f hf]

theorem ActsAsCentral.mul {u v : U} {z z' : Z} (h : ActsAsCentral A χ u z)
    (h' : ActsAsCentral A χ v z') : ActsAsCentral A χ (u * v) (z * z') := by
  intro f hf y
  rw [Subalgebra.coe_mul,mul_assoc,h f hf,← mul_assoc,← Subalgebra.mem_center_iff.mp z.2 v,
    mul_assoc,h' f hf,← mul_assoc,Subalgebra.mem_center_iff.mp z.2]

theorem ActsAsCentral.generator {x : L} (hx : x ∈ A) :
    ActsAsCentral A χ (ι ℂ x) (algebraMap ℂ Z (χ x)) := by
  intro f hf y
  rw [hf x hx,Subalgebra.coe_algebraMap,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
    one_mul,map_smul,smul_eq_mul]

variable [FiniteDimensional ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I)
  (ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ)
  (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
    lift ℂ π z.val v = ψ z • v) (hc : ¬ C.Acyclic A χ)

include hs hc in
theorem central_zero_of_not_acyclic {z : Z} (h : ActsAsCentral A χ 0 z) : ψ z = 0 := by
  by_contra hn
  apply hc
  apply C.acyclic_of_central_identity LieHom.id (fun _ _ he => he)
    (fun x _ => ⟨x,rfl⟩) ((ψ z)⁻¹ • z)
  · intro v
    change lift ℂ π ((ψ z)⁻¹ • z.val) v = v
    rw [map_smul,LinearMap.smul_apply,hs z v,inv_smul_smul₀ hn]
  · intro f hf
    have hz := h f hf 1
    rw [zero_mul,map_zero,mul_one] at hz
    change f ((ψ z)⁻¹ • z.val) = 0
    rw [map_smul,← hz,smul_zero]

variable {D : Type w} [CommRing D] [Algebra ℂ D] {H : LieSubalgebra ℂ L}
  (j : D →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L) (e : Module.Dual ℂ H → D →ₐ[ℂ] ℂ)
local notation "S" => SymmetricAlgebra ℂ H

/-- A polynomial and a scalar are matched by a common element of the auxiliary
algebra and an ambient central operator agreeing on covariants. -/
def centralEvaluation (p : S) (x : ℂ) : Prop :=
  ∃ (a : D) (z : Z), (∀ Λ, e Λ a = SymmetricAlgebra.lift Λ p) ∧
    ActsAsCentral A χ (j a) z ∧ ψ z = x

variable (he : ∀ a, (∀ Λ, e Λ a = 0) → a = 0)
include hs hc he

theorem partial_centralEvaluation :
    PartialEvaluation (centralEvaluation (A := A) (χ := χ) ψ j e) where
  scalar c := by
    refine ⟨algebraMap ℂ D c,algebraMap ℂ Z c,fun Λ => by simp,?_,by simp⟩
    rw [j.commutes]
    exact ActsAsCentral.scalar c
  add := by
    rintro p q x y ⟨a,z,ha,hz,rfl⟩ ⟨b,t,hb,ht,rfl⟩
    refine ⟨a+b,z+t,fun Λ => by rw [map_add,map_add,ha,hb],?_,map_add _ _ _⟩
    rw [map_add]
    exact hz.add ht
  mul := by
    rintro p q x y ⟨a,z,ha,hz,rfl⟩ ⟨b,t,hb,ht,rfl⟩
    refine ⟨a*b,z*t,fun Λ => by rw [map_mul,map_mul,ha,hb],?_,map_mul _ _ _⟩
    rw [map_mul]
    exact hz.mul ht
  zero := by
    rintro x ⟨a,z,ha,hz,rfl⟩
    rw [he a (fun Λ => (ha Λ).trans (map_zero _)),map_zero] at hz
    exact C.central_zero_of_not_acyclic ψ hs hc hz

/-- A separating family on the auxiliary algebra interpolating the ambient
Verma characters supplies a Harish-Chandra parameter with prescribed values
at all Cartan elements in the covariance algebra represented by that family. -/
theorem parameter_of_centralEvaluation (hC : IsSplitCartan H) {Y : H} (hY : IsRealRegular H Y)
    (B : WeightBasis H)
    (hp : ∀ z : Z, ∃ a, (∀ Λ, e Λ a = vermaCharacter hC hY (Λ + B.rho Y) z) ∧
      ActsAsCentral A χ (j a) z) :
    ∃ Λ : Module.Dual ℂ H, IsHarishChandraParameter H Λ ψ ∧
      ∀ X : H, (X : L) ∈ A → ∀ a, j a = ι ℂ (X : L) →
        (∀ μ, e μ a = μ X + B.rho Y X) → Λ X + B.rho Y X = χ X := by
  obtain ⟨Λ,hΛ,hev⟩ := exists_parameter_of_evaluation hC hY B ψ
    (C.partial_centralEvaluation ψ hs hc j e he) (by
      intro z p hz
      obtain ⟨a,ha,h⟩ := hp z
      exact ⟨a,z,fun μ => (ha μ).trans (hz μ),h,rfl⟩)
  refine ⟨Λ,hΛ,?_⟩
  intro X hx a ha hv
  let p := SymmetricAlgebra.ι ℂ H X + algebraMap ℂ S (B.rho Y X)
  have h : centralEvaluation (A := A) (χ := χ) ψ j e p (χ X) := by
    refine ⟨a,algebraMap ℂ Z (χ X),fun μ => by simp [p,hv],?_,by simp⟩
    rw [ha]
    exact ActsAsCentral.generator hx
  simpa [p] using hev _ _ h

end Langlands.RealReductive.VoganLieResolution
