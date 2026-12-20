import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic

/-! # Galois actions on roots, `a`-data, `χ`-data and the factors `Δ_II`, `Δ_IV`

Langlands–Shelstad, *On the definition of transfer factors*, §§2.2, 2.5, 3.3 and 3.6, on the
character lattice of a torus with its Galois action.
-/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative

universe u v w

section Lattice

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
variable {X : Type w} [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X)

/-- A finite set of characters stable under the Galois action and under negation and not
containing `0`: the set of roots of a maximal torus with its Galois action. -/
structure IsGaloisRootSet (R : Finset X) : Prop where
  galois_mem : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ R, ρ σ α ∈ R
  neg_mem : ∀ α ∈ R, -α ∈ R
  zero_not_mem : (0 : X) ∉ R

/-- Two characters lie in the same Galois orbit. -/
def orbitSetoid : Setoid X where
  r α β := ∃ σ : K ≃ₐ[F] K, ρ σ β = α
  iseqv := by
    refine ⟨fun α => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro α β ⟨σ, h⟩
      exact ⟨σ⁻¹, by rw [← h]; exact Representation.inv_self_apply ρ σ β⟩
    · rintro α β γ ⟨σ, h⟩ ⟨τ, h'⟩
      exact ⟨σ * τ, by rw [map_mul, Module.End.mul_apply, h', h]⟩

/-- The Galois orbits of a finite set of characters. -/
def orbits (S : Finset X) : Finset (Quotient (orbitSetoid ρ)) := by
  classical
  exact S.image (Quotient.mk (orbitSetoid ρ))

/-- The Galois orbit of the character `α` is symmetric: it contains `-α`. -/
def IsSymmetric (α : X) : Prop :=
  ∃ σ : K ≃ₐ[F] K, ρ σ α = -α

/-- The units of the field `F_α` cut out by the stabilizer `Γ_α` of `α`: the units of `K` fixed
by every Galois automorphism fixing `α`. When `K/F` is Galois this is `F_α^×`. -/
def rootFieldUnits (α : X) : Subgroup Kˣ where
  carrier := {x | ∀ σ : K ≃ₐ[F] K, ρ σ α = α → σ (x : K) = x}
  one_mem' := fun σ _ => by simp
  mul_mem' := fun {x y} hx hy σ hσ => by simp [hx σ hσ, hy σ hσ]
  inv_mem' := fun {x} hx σ hσ => by
    simp only [Units.val_inv_eq_inv_val, map_inv₀, hx σ hσ]

/-- The units of the field `F_{±α}` cut out by the stabilizer `Γ_{±α}` of `{α, -α}`. -/
def pmRootFieldUnits (α : X) : Subgroup Kˣ where
  carrier := {x | ∀ σ : K ≃ₐ[F] K, (ρ σ α = α ∨ ρ σ α = -α) → σ (x : K) = x}
  one_mem' := fun σ _ => by simp
  mul_mem' := fun {x y} hx hy σ hσ => by simp [hx σ hσ, hy σ hσ]
  inv_mem' := fun {x} hx σ hσ => by
    simp only [Units.val_inv_eq_inv_val, map_inv₀, hx σ hσ]

/-- For a symmetric root `α`, the unit `x` is a norm from `F_α` to `F_{±α}`: `x = y τ(y)` with
`y ∈ F_α^×` and `τ` an automorphism sending `α` to `-α`, which restricts to the nontrivial
automorphism of the quadratic extension `F_α / F_{±α}`. -/
def IsRootNorm (α : X) (x : Kˣ) : Prop :=
  ∃ y ∈ rootFieldUnits ρ α, ∃ τ : K ≃ₐ[F] K, ρ τ α = -α ∧ (x : K) = y * τ (y : K)

/-- `a`-data for the Galois action on `R` (Langlands–Shelstad §2.2): `a_{σα} = σ(a_α)` and
`a_{-α} = -a_α`. -/
structure IsADatum (R : Finset X) (a : X → Kˣ) : Prop where
  galois : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ R, (a (ρ σ α) : K) = σ (a α : K)
  neg : ∀ α ∈ R, (a (-α) : K) = -(a α : K)

open Classical in
/-- `χ`-data for the Galois action on `R` (Langlands–Shelstad §2.5, local case). The function
`χ α` is required to be a character on `F_α^×`; its values off `F_α^×` play no role.
The conditions are `χ_{σα} = χ_α ∘ σ⁻¹`, `χ_{-α} = χ_α⁻¹`, and for symmetric `α` the
restriction of `χ_α` to `F_{±α}^×` is the quadratic character of `F_α/F_{±α}`, the character
with kernel the norms from `F_α^×`. -/
structure IsChiDatum (R : Finset X) (χ : X → Kˣ → ℂˣ) : Prop where
  map_mul : ∀ α ∈ R, ∀ x ∈ rootFieldUnits ρ α, ∀ y ∈ rootFieldUnits ρ α,
    χ α (x * y) = χ α x * χ α y
  galois : ∀ (σ : K ≃ₐ[F] K), ∀ α ∈ R, ∀ x ∈ rootFieldUnits ρ α,
    χ (ρ σ α) (Units.map (σ : K →* K) x) = χ α x
  neg : ∀ α ∈ R, ∀ x ∈ rootFieldUnits ρ α, χ (-α) x = (χ α x)⁻¹
  quadratic : ∀ α ∈ R, IsSymmetric ρ α → ∀ x ∈ pmRootFieldUnits ρ α,
    χ α x = if IsRootNorm ρ α x then 1 else -1

/-- The continuity of `χ`-data, for a topology on `K` inducing the topologies of the fields
`F_α`. -/
def IsContinuousChiDatum [TopologicalSpace K] (R : Finset X) (χ : X → Kˣ → ℂˣ) : Prop :=
  ∀ α ∈ R, ContinuousOn (χ α) (rootFieldUnits ρ α : Set Kˣ)

/-- A point of the torus over `F` with character lattice `X`: a homomorphism `X → K^×`
commuting with the Galois actions, `γ(σχ) = σ(γ(χ))`. -/
def IsRationalPoint (γ : Multiplicative X →* Kˣ) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (x : X), (γ (ofAdd (ρ σ x)) : K) = σ (γ (ofAdd x) : K)

end Lattice

section Factors

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
variable {X : Type w} [AddCommGroup X] (ρ : Representation ℤ (K ≃ₐ[F] K) X)

/-- The value `α(γ) ∈ K` of the character `α` at the point `γ`. -/
def rootValue (γ : Multiplicative X →* Kˣ) (α : X) : K := (γ (ofAdd α) : K)

/-- The argument `(α(γ) - 1)/a_α` of Langlands–Shelstad (3.3). -/
def rootArgument (a : X → Kˣ) (γ : Multiplicative X →* Kˣ) (α : X) : K :=
  (rootValue γ α - 1) / (a α : K)

/-- A function on `K^×` evaluated at an element of `K`, extended by `0` at `0`. -/
def chiValue (f : Kˣ → ℂˣ) (x : K) : ℂ := by
  classical
  exact if h : x = 0 then 0 else (f (Units.mk0 x h) : ℂ)

/-- The factor `Δ_II` of Langlands–Shelstad (3.3): the product over representatives `α` of the
Galois orbits of roots outside `H` of `χ_α((α(γ) - 1)/a_α)`. Here `R` is the set of roots of
`T` in `G^*`, `RH ⊆ R` the roots coming from `H`, and the representative of each orbit is
the one chosen by `Quotient.out`. -/
def deltaII (R RH : Finset X) (a : X → Kˣ) (χ : X → Kˣ → ℂˣ)
    (γ : Multiplicative X →* Kˣ) : ℂ := by
  classical
  exact ∏ O ∈ orbits ρ (R \ RH), chiValue (χ O.out) (rootArgument a γ O.out)

/-- The element of `F` whose image in `K` is `x`, when it exists, and `0` otherwise. -/
def descend (x : K) : F := by
  classical
  exact if h : ∃ y : F, algebraMap F K y = x then h.choose else 0

/-- The Weyl discriminant `D(γ) = |∏_{α ∈ R} (α(γ) - 1)|^{1/2}` of Langlands–Shelstad (3.6),
for the absolute value `v` of `F`. The product is Galois invariant, hence lies in `F` when
`K/F` is Galois. -/
def weylDiscriminant (v : AbsoluteValue F ℝ) (R : Finset X) (γ : Multiplicative X →* Kˣ) : ℝ :=
  Real.sqrt (v (descend (∏ α ∈ R, (rootValue γ α - 1))))

/-- The factor `Δ_IV = D_{G^*}(γ) D_H(γ_H)⁻¹` of Langlands–Shelstad (3.6), with the roots of
`T_H` in `H` transported to the subset `RH` of the roots `R` of `T` in `G^*`. -/
def deltaIV (v : AbsoluteValue F ℝ) (R RH : Finset X) (γ : Multiplicative X →* Kˣ) : ℝ :=
  weylDiscriminant v R γ / weylDiscriminant v RH γ

end Factors

section Independence

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
variable {X : Type w} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}

/-- The argument of Langlands–Shelstad (3.3) is Galois equivariant:
`(σα(γ) - 1)/a_{σα} = σ((α(γ) - 1)/a_α)`. -/
theorem rootArgument_galois {R : Finset X} {a : X → Kˣ} {γ : Multiplicative X →* Kˣ}
    (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ γ) (σ : K ≃ₐ[F] K) {α : X} (hα : α ∈ R) :
    rootArgument a γ (ρ σ α) = σ (rootArgument a γ α) := by
  simp only [rootArgument, rootValue, hγ σ α, ha.galois σ α hα, map_div₀, map_sub, map_one]

/-- The term `χ_α((α(γ) - 1)/a_α)` of Langlands–Shelstad (3.3) is constant on Galois orbits. -/
theorem chiValue_rootArgument_galois {R : Finset X} {a : X → Kˣ} {χ : X → Kˣ → ℂˣ}
    {γ : Multiplicative X →* Kˣ} (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hγ : IsRationalPoint ρ γ) (σ : K ≃ₐ[F] K) {α : X} (hα : α ∈ R) :
    chiValue (χ (ρ σ α)) (rootArgument a γ (ρ σ α)) = chiValue (χ α) (rootArgument a γ α) := by
  rw [rootArgument_galois ha hγ σ hα]
  by_cases h : rootArgument a γ α = 0
  · simp [chiValue, h]
  · have hσ : σ (rootArgument a γ α) ≠ 0 := by simpa using h
    have hmem : Units.mk0 (rootArgument a γ α) h ∈ rootFieldUnits ρ α := by
      intro τ hτ
      have := rootArgument_galois ha hγ τ hα
      rw [hτ] at this
      exact this.symm
    have hunit : Units.mk0 (σ (rootArgument a γ α)) hσ =
        Units.map (σ : K →* K) (Units.mk0 (rootArgument a γ α) h) := by
      ext; rfl
    simp [chiValue, h, hσ, hunit, hχ.galois σ α hα _ hmem]

open Classical in
/-- `Δ_II` does not depend on the choice of orbit representatives (Langlands–Shelstad, remark
after (3.3)): for any choice `r` of a root in each orbit, the product over the orbits of
`χ_{r(O)}((r(O)(γ) - 1)/a_{r(O)})` equals `deltaII`. -/
theorem deltaII_eq_prod_of_representatives {R RH : Finset X} {a : X → Kˣ}
    {χ : X → Kˣ → ℂˣ} {γ : Multiplicative X →* Kˣ} (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ) (hγ : IsRationalPoint ρ γ)
    (r : Quotient (orbitSetoid ρ) → X)
    (hr : ∀ O ∈ orbits ρ (R \ RH), r O ∈ R ∧ Quotient.mk (orbitSetoid ρ) (r O) = O) :
    deltaII ρ R RH a χ γ =
      ∏ O ∈ orbits ρ (R \ RH), chiValue (χ (r O)) (rootArgument a γ (r O)) := by
  unfold deltaII
  refine Finset.prod_congr rfl fun O hO => ?_
  obtain ⟨hrR, hrO⟩ := hr O hO
  have hout : Quotient.mk (orbitSetoid ρ) O.out = Quotient.mk (orbitSetoid ρ) (r O) := by
    rw [Quotient.out_eq, hrO]
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[F] K, ρ σ (r O) = O.out := Quotient.exact hout
  rw [← hσ, chiValue_rootArgument_galois ha hχ hγ σ hrR]

end Independence

end Langlands.Endoscopy.TransferFactor
