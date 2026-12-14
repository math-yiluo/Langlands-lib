import Langlands.Shimura.PEL.HarrisKottwitzTraceOne
import Langlands.Shimura.PEL.RegularSelfDualLattice

/-! # Self-dual regular lattices with unramified quadratic center -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R k A : Type*} [CommRing R] [Field k] [Ring A] [Algebra R A] [Algebra k A]

/-- The subalgebra of right multipliers preserving a lattice. -/
def regularOrder (Λ : Submodule R A) : Subalgebra R A where
  carrier := {a | ∀ x ∈ Λ, x * a ∈ Λ}
  mul_mem' := fun ha hb x hx => by rw [← mul_assoc]; exact hb _ (ha _ hx)
  add_mem' := fun ha hb x hx => by rw [mul_add]; exact Λ.add_mem (ha _ hx) (hb _ hx)
  algebraMap_mem' := fun r x hx => by rw [← Algebra.commutes, ← Algebra.smul_def]; exact Λ.smul_mem r hx

theorem regularOrder_finite [IsNoetherianRing R] (Λ : Submodule R A) [Module.Finite R Λ]
    (hspan : Submodule.span k (Λ : Set A) = ⊤) : Module.Finite R (regularOrder Λ) := by
  let f : regularOrder Λ →ₗ[R] (Λ →ₗ[R] Λ) :=
    { toFun := fun a => ((LinearMap.mulRight R (a : A)).comp Λ.subtype).codRestrict Λ
        (fun x => a.prop _ x.prop)
      map_add' := fun a b => by ext x; exact mul_add (x : A) (a : A) (b : A)
      map_smul' := fun r a => by ext x; exact mul_smul_comm r (x : A) (a : A) }
  have : Module.Finite R (Λ →ₗ[R] Λ) := ⟨IsNoetherian.noetherian _⟩
  apply Module.Finite.of_injective f
  intro a b h
  have e : LinearMap.mulRight k (a : A) = LinearMap.mulRight k (b : A) := by
    apply LinearMap.ext_on hspan
    intro x hx
    exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x,hx⟩ : Λ))
  exact Subtype.ext (by simpa using DFunLike.congr_fun e 1)

variable [Algebra R k] [IsScalarTower R k A]

/-- View the adjoint involution on the rational algebra as linear over the integers. -/
def integralAdjoint (R : Type*) [CommRing R] [Algebra R A] [Algebra R k] [IsScalarTower R k A]
    (σ : AlgebraInvolution k A) : AlgebraInvolution R A where
  linear := σ.linear.restrictScalars R
  map_one := σ.map_one
  map_mul := σ.map_mul
  involutive := σ.involutive

variable [IsNoetherianRing R] [IsLocalRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [T2Space R]

theorem regularOrder_normalization (σ : AlgebraInvolution k A) (Λ : Submodule R A)
    [Module.Finite R Λ] (hspan : Submodule.span k (Λ : Set A) = ⊤)
    (T : CentralTraceOne (regularOrder Λ) (integralAdjoint R σ))
    (s : Aˣ) (hs : σ (s : A) = s) (hΛ : ∀ x : A, x * (s : A) ∈ Λ ↔ x ∈ Λ) :
    ∃ g : Aˣ, (∀ x : A, x * (g : A) ∈ Λ ↔ x ∈ Λ) ∧ (g : A) * s * σ g = 1 := by
  have := regularOrder_finite Λ hspan
  have hi : (↑s⁻¹ : A) ∈ regularOrder Λ := by
    intro x hx
    apply (hΛ _).mp
    rwa [mul_assoc, s.inv_mul, mul_one]
  obtain ⟨g,hg,hgi,hn⟩ := T.normalize s hs (fun x hx => (hΛ x).mpr hx) hi
  refine ⟨g, fun x => ⟨fun hx => ?_, hg x⟩, hn⟩
  simpa only [mul_assoc, g.mul_inv, mul_one] using hgi _ hx

/-- Make a regular lattice identification isometric by a unit of the reference right order. -/
def regularOrderIsometry [FiniteDimensional k A]
    (τ σ : AlgebraInvolution k A) (Λ Λ' : Submodule R A) [Module.Finite R Λ]
    (hspan : Submodule.span k (Λ : Set A) = ⊤)
    (T : CentralTraceOne (regularOrder Λ) (integralAdjoint R σ))
    (ψ φ : LinearMap.BilinForm k A)
    (hψ : ψ.Nondegenerate) (hφ : φ.Nondegenerate) (hψalt : ψ.IsAlt) (hφalt : φ.IsAlt)
    (hψleft : FormRespectsInvolution τ ψ) (hφleft : FormRespectsInvolution τ φ)
    (hψright : ∀ b x y : A, ψ (x * b) y = ψ x (y * σ b))
    (hΛ : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ψ x y ∈ (algebraMap R k).range)
    (hΛ' : ∀ x, x ∈ Λ' ↔ ∀ y ∈ Λ', φ x y ∈ (algebraMap R k).range)
    (e : Aˣ) (he : ∀ x : A, x * (e : A) ∈ Λ' ↔ x ∈ Λ) :
    RightLatticeIsometry Λ Λ' ψ φ :=
  rightLatticeIsometryOfNormalization τ σ Λ Λ' ψ φ hψ hφ hψalt hφalt hψleft hφleft
    hψright hΛ hΛ' e he (regularOrder_normalization σ Λ hspan T)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
