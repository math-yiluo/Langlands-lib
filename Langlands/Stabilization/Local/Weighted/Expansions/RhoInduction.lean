import Langlands.Stabilization.Local.Weighted.Expansions.ClassInduction

/-! # Orbital representatives and their induction -/

noncomputable section
open Filter Topology Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s u' v' z' e

/-- Transpose of a constant term on the indicated geometric fibres. -/
def induceAt {A : Tests.{u,v}} {A' : Tests.{u',v'}} (p : Filter A.Index) (q : Filter A'.Index)
    (r : A'.Q →ₗ[ℂ] A.Q) (hr : ∀ f ∈ vanishing A' q, r f ∈ vanishing A p) :
    geometricAt A p →ₗ[ℂ] geometricAt A' q :=
  (r.dualMap.comp (geometricAt A p).subtype).codRestrict _ fun γ =>
    (Submodule.mem_dualAnnihilator _).mpr fun f hf =>
      (Submodule.mem_dualAnnihilator γ.val).mp γ.property _ (hr f hf)

/-- Value before passing to the germ and the quotient by the annihilator.
The scalar `z i` is the value of the class sum for the orbital generator `B i`. -/
def rhoValue {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (B : Module.Basis ι ℂ V) (z : ι → ℂ) : V →ₗ[ℂ] V :=
  B.constr ℂ fun i => z i • B i

/-- The representatives give the specified tensor coefficients on all tests. -/
def RhoValueStatement : Prop :=
  ∀ (A : Tests.{u,v}) (p : Filter A.Index)
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)
    (ι : Type z) (B : Module.Basis ι ℂ (geometricAt A p))
    (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (I : Type) [Fintype I] (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (b : ι → Finset (I → ℤ) → ℝ),
    (∃ hb : ∀ i, germ F I (classSum F S n J (b i)) ∈ U F S n J, ∀ γ f,
      (testCoefficient (U F S n J) (orbitalTest p r) (rhoJ p r B F S n J b hb γ) f).val =
        germ F I (fun a => (rhoValue B (fun i => classSum F S n J (b i) a) γ).val (r f))) ∧
    (∀ N : ℕ, 0 < N →
      ∃ hb : ∀ i, germ F I (rationalClassSum F N S n J (b i)) ∈ rationalU F N S n J, ∀ γ f,
        (testCoefficient (rationalU F N S n J) (orbitalTest p r)
          (rationalRhoJ F N p r B S n J b hb γ) f).val =
          germ F I (fun a =>
            (rhoValue B (fun i => rationalClassSum F N S n J (b i) a) γ).val (r f)))

/-- Induction on the normalized orbital basis. Projection of the orbit
vectors is required only on the support of each induced generator. -/
def RhoInductionStatement : Prop :=
  RhoValueStatement.{u,v,w,z,s} ∧
  ∀ (A : Tests.{u,v}) (A' : Tests.{u',v'}) (p : Filter A.Index) (q : Filter A'.Index)
    (r : A'.Q →ₗ[ℂ] A.Q) (hr : ∀ f ∈ vanishing A' q, r f ∈ vanishing A p)
    (ι : Type z) (κ : Type z') (B : Module.Basis ι ℂ (geometricAt A p))
    (C : Module.Basis κ ℂ (geometricAt A' q))
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K : Type) [Fintype I] [Fintype K] (D : LeviRootRestriction E I K)
    (χ : (I → ℤ) → Module.Dual ℝ E) (ψ : (K → ℤ) → Module.Dual ℝ E)
    (c : (I → ℤ) → E) (ρ : κ → (I → ℤ) → E) (τ : ι → (K → ℤ) → E),
    let P := induceAt p q r hr
    (∀ i, ∀ j ∈ (C.repr (P (B i))).support, OrbitProjection D χ ψ c (ρ j) (τ i)) →
    ∀ (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (J : Submodule ℤ (I → ℤ))
      (γ : geometricAt A p),
    (∀ a : Torus F I,
      rhoValue C (fun j => classSum F D.T D.n J (basisWeight χ (ρ j)) a) (P γ) =
        ∑ L ∈ D.levis, ∑ J' ∈ D.above L J, (descentD D.aG D.aR D.aM L : ℂ) •
          P (rhoValue B (fun i => classSum F (D.lower L) D.n J' (basisWeight ψ (τ i))
            (torusMap D.M a)) γ)) ∧
    (∀ N : ℕ, 0 < N → ∀ᶠ a : Torus F I in 𝓝 1,
      rhoValue C (fun j => rationalClassSum F N D.T D.n J (basisWeight χ (ρ j)) a) (P γ) =
        ∑ L ∈ D.levis, ∑ J' ∈ D.above L J, (descentD D.aG D.aR D.aM L : ℂ) •
          P (rhoValue B (fun i => rationalClassSum F N (D.lower L) D.n J' (basisWeight ψ (τ i))
            (torusMap D.M a)) γ))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.induceAt
#check Langlands.Stabilization.Local.Weighted.Expansions.RhoValueStatement
#check Langlands.Stabilization.Local.Weighted.Expansions.RhoInductionStatement
