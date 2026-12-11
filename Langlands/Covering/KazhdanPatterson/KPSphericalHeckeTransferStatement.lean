import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.LocalField.ResidueNormalization

/-! # The spherical Hecke algebra of a Kazhdan–Patterson cover and its transfer from `GL_r` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u

section Hecke

variable {G : Type*} [Group G] (K : Subgroup G) {C : Type*} [Group C] (ζ : C →* G)
  (χ : C →* ℂˣ)

/-- `φ : G → ℂ` is a spherical function with central character `χ` for the subgroup `K` and the
central homomorphism `ζ : C → G`: it is `K`-bi-invariant, satisfies `φ(ζ(c) g) = χ(c)⁻¹ φ(g)`,
and vanishes outside finitely many double cosets `K s ζ(C) K`. When `K` is compact and open,
the last condition says that `φ` has compact support modulo `ζ(C)`. -/
def IsSphericalHeckeFunction (φ : G → ℂ) : Prop :=
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g, φ (k₁ * g * k₂) = φ g) ∧
    (∀ c g, φ (ζ c * g) = ((χ c)⁻¹ : ℂˣ) * φ g) ∧
    ∃ S : Finset G, ∀ g, φ g ≠ 0 → ∃ s ∈ S, ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ c, g = k₁ * s * ζ c * k₂

/-- The convolution `(φ ⋆ ψ)(g) = ∑_{x ∈ G / K ζ(C)} φ(x) ψ(x⁻¹ g)`, summed over representatives
of the left cosets of `K ⊔ ζ(C)` (a `finsum`, which is `0` when infinitely many summands are
nonzero). On an abstract group, finite double-coset support does not bound the number of
nonzero summands. In the setting of the Hecke algebras below — `G` locally compact Hausdorff, `K`
compact and open, `ζ(C)` central with closed image, `φ` and `ψ` spherical with the same central
character — each supporting double coset `K s ζ(C) K` is covered by finitely many left cosets
`x K ζ(C)`, so only finitely many summands are nonzero; the summand does not depend on the
representative, because the central factors cancel and `φ`, `ψ` are bi-invariant; and the sum is
the integral of `φ(x) ψ(x⁻¹ g)` over `G / ζ(C)` for the Haar measure giving `K ζ(C) / ζ(C)`
measure one. -/
def sphericalConvolution (φ ψ : G → ℂ) (g : G) : ℂ :=
  ∑ᶠ x : G ⧸ (K ⊔ ζ.range), φ (Quotient.out x) * ψ ((Quotient.out x)⁻¹ * g)

/-- `φ` is the function on the double coset `K x ζ(C) K` with value `a χ(c)⁻¹` at
`k₁ x ζ(c) k₂`, vanishing elsewhere. Such a function exists exactly when these values are
consistent. -/
def IsSphericalCosetFunction (x : G) (a : ℂ) (φ : G → ℂ) : Prop :=
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ c, φ (k₁ * x * ζ c * k₂) = a * ((χ c)⁻¹ : ℂˣ)) ∧
    ∀ g, (¬ ∃ k₁ ∈ K, ∃ k₂ ∈ K, ∃ c, g = k₁ * x * ζ c * k₂) → φ g = 0

end Hecke

section HalfModulus

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ}

/-- The value `μ(diag(a)) = |a^ρ|_F = ∏_{i < j} |aᵢ / aⱼ|_F^{1/2}` of the half modulus of the
upper triangular Borel subgroup at a diagonal matrix (Kazhdan–Patterson 1984, §I.1, p. 58),
with `|·|_F` the normalized absolute value. -/
def kpDiagonalHalfModulus (a : Fin r → Fˣ) : ℝ :=
  ∏ i : Fin r, ∏ j : Fin r,
    if i < j then Real.sqrt (LocalField.residueNormalizedAbsoluteValue F ((a i : F) / a j)) else 1

end HalfModulus

/-- Kazhdan and Patterson, *Towards a generalized Shimura correspondence* (1986), §3,
Theorems 3.3 and 3.4. Let `F` be of characteristic zero (the standing assumption of the paper,
p. 163) and contain `n` distinct `n`-th roots of unity, with `|n|_F = 1` (§3, p. 191), let
`G̃` be the Kazhdan–Patterson cover of `GL_r(F)` and `K*` the lift of `K = GL_r(𝒪)` given by the
normalized integral splitting. Let `χ̃` be a genuine character of the centre `Z̃` of `G̃`,
trivial on `Z̃ ∩ K*`, and `χ(z) = χ̃(s(zⁿ))`. With `t(h) = s(hⁿ)` on diagonal matrices and
`μ = |·^ρ|`: (3.3 i) the functions `φ̃_{t(h)}` with value `μ(t(h)) χ̃(z)⁻¹` at `k₁ t(h) z k₂` are
well defined and span the genuine spherical Hecke algebra `H̃_χ̃`; (3.3 ii) `H̃_χ̃` is
commutative; (3.4) the linear map `t_!` with `φ_h ↦ φ̃_{t(h)}` for the dominant Cartan
representatives `h` is a bijection `H_χ → H̃_χ̃` that preserves convolution. -/
def KPSphericalHeckeTransferStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0),
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (r : ℕ) (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)), IsKPNormalizedIntegralSplitData G D hn →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (χt : Subgroup.center G.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ),
    (∀ a : rootsOfUnity n F, χt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Subgroup.center G.Extension, (z : G.Extension) ∈ D.lift.range → χt z = 1) →
    (∀ z : Fˣ, χt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = χ z) →
    let K := GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
    let Kt : Subgroup G.Extension := D.lift.range
    let Zt := (Subgroup.center G.Extension).subtype
    let t : (Fin r → Fˣ) → G.Extension := fun a => sectionMap G (diagonalUnits (a ^ n))
    let IsBasis (a : Fin r → Fˣ) (φ : GeneralLinear r F → ℂ) : Prop :=
      IsSphericalCosetFunction K GeneralLinear.scalar χ (diagonalUnits a)
        (kpDiagonalHalfModulus F a) φ
    let IsCoverBasis (a : Fin r → Fˣ) (φt : G.Extension → ℂ) : Prop :=
      IsSphericalCosetFunction Kt Zt χt (t a) (kpDiagonalHalfModulus F (a ^ n)) φt
    let Hecke : Set (GeneralLinear r F → ℂ) :=
      {φ | IsSphericalHeckeFunction K GeneralLinear.scalar χ φ}
    let CoverHecke : Set (G.Extension → ℂ) := {φt | IsSphericalHeckeFunction Kt Zt χt φt}
    -- Cartan representatives `diag(ϖ^{f₁}, …, ϖ^{f_r})` up to units have `f₁ ≥ ⋯ ≥ f_r`.
    let IsDominant (a : Fin r → Fˣ) : Prop :=
      ∀ i j : Fin r, i ≤ j → LocalField.residueNormalizedAbsoluteValue F (a i : F) ≤
        LocalField.residueNormalizedAbsoluteValue F (a j : F)
    -- Theorem 3.3 (i), and its case `n = 1` for `GL_r(F)`.
    (∀ a, ∃ φ, IsBasis a φ) ∧ (∀ a, ∃ φt, IsCoverBasis a φt) ∧
    (∀ φt ∈ CoverHecke, φt ∈ Submodule.span ℂ {φ' | ∃ a, IsCoverBasis a φ'}) ∧
    -- Theorem 3.3 (ii).
    (∀ φt ∈ CoverHecke, ∀ ψt ∈ CoverHecke,
      sphericalConvolution Kt Zt φt ψt = sphericalConvolution Kt Zt ψt φt) ∧
    -- Theorem 3.4.
    ∃ T : (GeneralLinear r F → ℂ) →ₗ[ℂ] (G.Extension → ℂ),
      (∀ a φ φt, IsDominant a → IsBasis a φ → IsCoverBasis a φt → T φ = φt) ∧
      Set.BijOn T Hecke CoverHecke ∧
      ∀ φ ∈ Hecke, ∀ ψ ∈ Hecke,
        T (sphericalConvolution K GeneralLinear.scalar φ ψ) =
          sphericalConvolution Kt Zt (T φ) (T ψ)

end Langlands.KazhdanPatterson
