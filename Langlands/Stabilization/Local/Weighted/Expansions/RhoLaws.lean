import Langlands.Stabilization.Local.Weighted.Expansions.Rho

/-! # Orbital evaluation, restriction and the empty class -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s w'

/-- Evaluation on generators, including the sign in the inverse expression. -/
def RhoEvaluationStatement : Prop :=
  ∀ (A : Tests.{u,v}) (L : Filter A.Index)
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)
    (ι : Type z) (B : Module.Basis ι ℂ (geometricAt A L))
    (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (I : Type) [Fintype I] (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (b : ι → Finset (I → ℤ) → ℝ),
    ∃ hb : ∀ i, germ F I (classSum F S n J (b i)) ∈ U F S n J,
      ∀ i, rhoJ L r B F S n J b hb (B i) =
        (⟨germ F I (classSum F S n J (b i)), hb i⟩ : U F S n J) ⊗ₜ[ℂ]
          (orbitalAnn L r).mkQ (B i) ∧
      ∀ f, (testCoefficient (U F S n J) (orbitalTest L r)
          (rhoJ L r B F S n J b hb (B i)) f).val =
            (B i).val (r f) • germ F I (classSum F S n J (b i)) ∧
        (testCoefficient (U F S n J) (orbitalTest L r)
          (inverseRhoJ L r B F S n J b hb (B i)) f).val =
            (B i).val (r f) • germ F I (inverseClassSum F S n J (b i))

/-- Projection from the lattice subsystem using the restriction-image
inclusion and agreement of the weights on the retained bases. -/
def RhoClassProjectionStatement : Prop :=
  ∀ (A : Tests.{u,v}) (L : Filter A.Index)
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)
    (T' : Type w') [AddCommGroup T'] [Module ℂ T'] (r' : T' →ₗ[ℂ] A.Q),
    LinearMap.range r ≤ LinearMap.range r' →
    ∀ (ι : Type z) (B : Module.Basis ι ℂ (geometricAt A L))
      (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (I : Type) [Fintype I] (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
      (b b' : ι → Finset (I → ℤ) → ℝ),
      (∀ i, ∀ C ∈ basesIn S n J, b' i C = b i C) →
      ∀ (hb : ∀ i, germ F I (classSum F S n J (b i)) ∈ U F S n J)
        (hb' : ∀ i, germ F I (classSum F (rootsIn S J) n J (b' i)) ∈ U F (rootsIn S J) n J),
      ∃ hU : U F (rootsIn S J) n J = U F S n J,
      ∃ h : orbitalAnn L r' ≤ orbitalAnn L r,
        let π := TensorProduct.map (Submodule.inclusion hU.le)
          ((orbitalAnn L r').mapQ (orbitalAnn L r) LinearMap.id h)
        π ∘ₗ rhoJ L r' B F (rootsIn S J) n J b' hb' = rhoJ L r B F S n J b hb ∧
        π ∘ₗ inverseRhoJ L r' B F (rootsIn S J) n J b' hb' = inverseRhoJ L r B F S n J b hb

/-- Rank zero with identity test restriction and the empty-product convention. -/
def RhoEmptyStatement : Prop :=
  ∀ (A : Tests.{u,v}) (L : Filter A.Index)
    (ι : Type z) (B : Module.Basis ι ℂ (geometricAt A L))
    (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (I : Type) [Fintype I] (S : Finset (I → ℤ)) (b : ι → Finset (I → ℤ) → ℝ),
    (∀ i, b i ∅ = 1) →
    ∀ hb : ∀ i, germ F I (classSum F S 0 ⊥ (b i)) ∈ U F S 0 ⊥,
      let r : A.Q →ₗ[ℂ] A.Q := LinearMap.id
      orbitalAnn L r = ⊥ ∧
      ∃ h : 1 ∈ U F S 0 ⊥, ∀ γ,
        rhoJ L r B F S 0 ⊥ b hb γ = (⟨1,h⟩ : U F S 0 ⊥) ⊗ₜ[ℂ] (orbitalAnn L r).mkQ γ

/-- The evaluation, projection and diagonal laws for the orbital coefficients. -/
def RhoLawsStatement : Prop :=
  RhoEvaluationStatement.{u,v,w,z,s} ∧ RhoClassProjectionStatement.{u,v,w,z,s,w'} ∧
    RhoEmptyStatement.{u,v,z,s}

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RhoLawsStatement
