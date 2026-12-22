import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace

/-! # Coefficient laws for rational roots on semisimple fibres -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s w'

/-- Evaluation on generators, including the sign in the inverse expression. -/
def RationalRhoEvaluationStatement : Prop :=
  ∀ (A : Tests.{u,v}) (L : Filter A.Index)
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)
    (ι : Type z) (B : Module.Basis ι ℂ (geometricAt A L))
    (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (I : Type) [Fintype I] (N : ℕ), 0 < N → ∀ (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ))
    (b : ι → Finset (I → ℤ) → ℝ),
    ∃ hb : ∀ i, germ F I (rationalClassSum F N S n J (b i)) ∈ rationalU F N S n J,
      ∀ i, rationalRhoJ F N L r B S n J b hb (B i) =
        (⟨germ F I (rationalClassSum F N S n J (b i)), hb i⟩ : rationalU F N S n J) ⊗ₜ[ℂ]
          (orbitalAnn L r).mkQ (B i) ∧
      ∀ f, (testCoefficient (rationalU F N S n J) (orbitalTest L r)
          (rationalRhoJ F N L r B S n J b hb (B i)) f).val =
            (B i).val (r f) • germ F I (rationalClassSum F N S n J (b i)) ∧
        (testCoefficient (rationalU F N S n J) (orbitalTest L r)
          ((((-1 : ℂ) ^ n) • rationalRhoJ F N L r B S n J b hb) (B i)) f).val =
            (B i).val (r f) • germ F I (((-1 : ℂ) ^ n • rationalClassSum F N S n J (b i)))

/-- Restrict the root set while retaining the nonzero weights, and project the
quotient by the smaller annihilator to the one by the larger annihilator. -/
def RationalRhoClassProjectionStatement : Prop :=
  ∀ (A : Tests.{u,v}) (L : Filter A.Index)
    (T : Type w) [AddCommGroup T] [Module ℂ T] (r : T →ₗ[ℂ] A.Q)
    (T' : Type w') [AddCommGroup T'] [Module ℂ T'] (r' : T' →ₗ[ℂ] A.Q),
    LinearMap.range r ≤ LinearMap.range r' →
    ∀ (ι : Type z) (B : Module.Basis ι ℂ (geometricAt A L))
      (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] (I : Type) [Fintype I] (N : ℕ), 0 < N →
      ∀ (S S' : Finset (I → ℤ)), S' ⊆ S → ∀ (n : ℕ) (J : Submodule ℤ (I → ℤ))
      (b b' : ι → Finset (I → ℤ) → ℝ),
      (∀ i, ∀ C ∈ basesIn S n J, b i C = if C ⊆ S' then b' i C else 0) →
      ∀ (hb : ∀ i, germ F I (rationalClassSum F N S n J (b i)) ∈ rationalU F N S n J)
        (hb' : ∀ i, germ F I (rationalClassSum F N S' n J (b' i)) ∈ rationalU F N S' n J),
      classes S' n ⊆ classes S n ∧
      (S' = rootsIn S J → rationalU F N S' n J = rationalU F N S n J) ∧
      (J ∉ classes S' n → rationalRhoJ F N L r B S n J b hb = 0) ∧
      ∃ hU : rationalU F N S' n J ≤ rationalU F N S n J,
      ∃ h : orbitalAnn L r' ≤ orbitalAnn L r,
        let π := TensorProduct.map (Submodule.inclusion hU)
          ((orbitalAnn L r').mapQ (orbitalAnn L r) LinearMap.id h)
        π ∘ₗ rationalRhoJ F N L r' B S' n J b' hb' = rationalRhoJ F N L r B S n J b hb

/-- Rank zero with identity test restriction and the empty-product convention. -/
def RationalRhoEmptyStatement : Prop :=
  ∀ (A : Tests.{u,v}) (L : Filter A.Index)
    (ι : Type z) (B : Module.Basis ι ℂ (geometricAt A L))
    (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (I : Type) [Fintype I] (N : ℕ), 0 < N → ∀ (S : Finset (I → ℤ)) (b : ι → Finset (I → ℤ) → ℝ),
    (∀ i, b i ∅ = 1) →
    ∀ hb : ∀ i, germ F I (rationalClassSum F N S 0 ⊥ (b i)) ∈ rationalU F N S 0 ⊥,
      let r : A.Q →ₗ[ℂ] A.Q := LinearMap.id
      orbitalAnn L r = ⊥ ∧
      ∃ h : 1 ∈ rationalU F N S 0 ⊥, ∀ γ,
        rationalRhoJ F N L r B S 0 ⊥ b hb γ = (⟨1,h⟩ : rationalU F N S 0 ⊥) ⊗ₜ[ℂ] (orbitalAnn L r).mkQ γ

/-- The evaluation, projection and diagonal laws for the orbital coefficients. -/
def RationalRhoLawsStatement : Prop :=
  RationalRhoEvaluationStatement.{u,v,w,z,s} ∧ RationalRhoClassProjectionStatement.{u,v,w,z,s,w'} ∧
    RationalRhoEmptyStatement.{u,v,z,s}

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RationalRhoLawsStatement
