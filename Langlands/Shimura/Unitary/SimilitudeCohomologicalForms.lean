import Langlands.Representation.Archimedean.GKModule
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair
import Langlands.Shimura.Unitary.SimilitudeAutomorphicForms
import Langlands.Shimura.Unitary.SimilitudeCoefficientModule

/-!
# Cohomological automorphic representations of the Harris similitude group

Let `GG` be the similitude group of `σ = D.rationalInvolution` for
`D : CentralSimpleUnitaryData E K A n`, with Harris charts `C`, and let
`D.archimedeanPair C` be its pair `(𝔤, K_∞)` (module
`Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`). This module defines an embedding and
cohomology condition on a representation `πf` of `GG(𝔸_f)` over a field `L` with an embedding
`j : L → ℂ`: some irreducible `(𝔤, K_∞)`-module with nonzero cohomology in degree `i` with
coefficients in an algebraic representation `ρ` of `GG ×_ℚ L`, tensored with `πf`, embeds
equivariantly into the automorphic forms. The condition makes no admissibility, irreducibility
or nonvanishing assumption on `πf` and no finiteness or irreducibility assumption on `ρ`, and it
names no level, and `D` may be a matrix algebra. Only in Kottwitz's setting, where `A` is a
division algebra (`D.IsDivision`) and the Shimura varieties are compact, for a nonzero finite part
whose base change to `ℂ` is irreducible, and in the signature range where every element of
`GG(ℝ)` has positive multiplier, does it give a nonzero term on the right of Matsushima's formula
for the cohomology of the Shimura varieties; the multiplicity space at a compact open level `K`
is nonzero only when `πf` has a nonzero `K`-fixed vector. Without division the varieties can be
noncompact and the formula in this form can fail (see the Markdown). The module contains:

* `coefficientKRepresentation`: the action of `K_∞` on the coefficient system
  `ξ = ℂ ⊗_{L} W` (module `Langlands.Shimura.Unitary.SimilitudeCoefficientModule`), and its
  compatibility `coefficientKRepresentation_coefficientLie` with the action of `𝔤_ℂ`
  through `Ad`;
* `automorphicKAction_automorphicLie_apply`: the same compatibility for the automorphic
  forms `𝒜(GG)` (module `Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`);
* `IsCohomologicalAutomorphicFinitePart D C j πf ρ i`: there are an irreducible
  `(𝔤, K_∞)`-module `π_∞` and an injective map `π_∞ ⊗_ℂ (ℂ ⊗_{L,j} V) → 𝒜(GG)` equivariant
  for `𝔤_ℂ`, `K_∞` and `GG(𝔸_f)`, such that `H^i(𝔤, K_∞; π_∞ ⊗ ξ) ≠ 0`.

The `(𝔤, K_∞)`-modules, their irreducibility and the relative cohomology of a tensor product
are the generic `HarishChandraPair.IsGKModule`, `IsIrreducibleGKModule` and
`HarishChandraPair.tensorCohomology`, whose cochains are the `K_∞`-equivariant relative
cochains of `(𝔤_ℂ, 𝔨_ℂ)`. See `SimilitudeCohomologicalForms.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Archimedean

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-! ### The coefficient system as a representation of `K_∞` -/

section Coefficients

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
variable {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The action of `K_∞` on the coefficient system `ξ = ℂ ⊗_L W`: the restriction of
`D.coefficientRepresentation ρ` along `K_∞ ⊆ GG(ℝ)`. -/
def coefficientKRepresentation :
    Representation ℂ (D.archimedeanCentralizer C) (ℂ ⊗[L] W) :=
  (D.coefficientRepresentation ρ).comp (D.archimedeanCentralizer C).subtype

@[simp] theorem coefficientKRepresentation_apply (k : D.archimedeanCentralizer C) :
    D.coefficientKRepresentation C ρ k =
      D.coefficientRepresentation ρ (k : D.rationalInvolution.Points ℝ) :=
  rfl

/-- The coefficient system satisfies the covariance condition of a `(𝔤, K_∞)`-module:
`k · dρ(x) = dρ(Ad(k) x) · k` for `k ∈ K_∞` and `x ∈ 𝔤_ℂ`. -/
theorem coefficientKRepresentation_coefficientLie (k : D.archimedeanCentralizer C)
    (x : D.complexLieAlgebra) (y : ℂ ⊗[L] W) :
    D.coefficientKRepresentation C ρ k (D.coefficientLie ρ x y) =
      D.coefficientLie ρ ((D.archimedeanPair C).ad k x) (D.coefficientKRepresentation C ρ k y) :=
  LinearMap.congr_fun (D.coefficientRepresentation_coefficientLie ρ
    (k : D.rationalInvolution.Points ℝ) x) y

end Coefficients

/-! ### Automorphic forms as a `(𝔤, K_∞)`-module -/

/-- Automorphic forms satisfy the covariance condition of a `(𝔤, K_∞)`-module:
`k · R(x) = R(Ad(k) x) · k` for `k ∈ K_∞` and `x ∈ 𝔤_ℂ`. -/
theorem automorphicKAction_automorphicLie_apply (k : D.archimedeanCentralizer C)
    (x : D.complexLieAlgebra) (φ : D.automorphicForms C) :
    D.automorphicKAction C k (D.automorphicLie C x φ) =
      D.automorphicLie C ((D.archimedeanPair C).ad k x) (D.automorphicKAction C k φ) :=
  LinearMap.congr_fun (D.automorphicKAction_automorphicLie C k x) φ

/-! ### The predicate -/

/-- **Cohomological automorphic finite parts of `GG`.** Let `L` be a field of characteristic
zero with an embedding `j : L → ℂ`, `πf` a representation of `GG(𝔸_f)` on an `L`-vector space
`V`, `ρ` an algebraic representation of `GG ×_ℚ L` on `W`, with coefficient system
`ξ = ℂ ⊗_{L,j} W`, and `i : ℕ`. Then `πf` is a *cohomological automorphic finite part in
degree `i` with coefficients `ρ`* if there are an irreducible `(𝔤, K_∞)`-module `π_∞` (with
carrier in `Type`) and an injective complex linear map
`Ψ : π_∞ ⊗_ℂ (ℂ ⊗_{L,j} V) → 𝒜(GG)` into the automorphic forms that intertwines
`π_∞(k) ⊗ 1` with right translation by `k ∈ K_∞`, `π_∞(x) ⊗ 1` with the derivative `R(x)` of
right translation for `x ∈ 𝔤_ℂ`, and `1 ⊗ πf(h)` with right translation by `h ∈ GG(𝔸_f)`,
such that `H^i(𝔤, K_∞; π_∞ ⊗ ξ) ≠ 0`.

This is an embedding and cohomology condition. It imposes no admissibility, irreducibility or
nonvanishing on `πf` and no finiteness or irreducibility on `ρ`; if `V = 0`, the map `Ψ = 0`
satisfies the intertwining conditions. The domain allows `A` to be a matrix algebra. In
Kottwitz's setting (`A` a division algebra, `D.IsDivision`, so that the Shimura varieties are
compact; `L` a number field, `πf` admissible and irreducible over `L̄`, `ρ` finite-dimensional and
irreducible over `L̄`), for `V ≠ 0` with `ℂ ⊗_{L,j} V` irreducible, it says that `π_∞ ⊗ πf`
occurs in the automorphic forms as a `(𝔤, K_∞)`- and `GG(𝔸_f)`-submodule. When moreover every
element of `GG(ℝ)` has positive multiplier (for example `n ≥ 3`, or a real place other than the
distinguished one), `π_∞` comes from an irreducible representation of `GG(ℝ)` and the term of
Matsushima's formula indexed by `π_∞` is nonzero in degree `i`. The division hypothesis is
needed for this comparison: the cited formula is for compact quotients, and for a matrix algebra
the predicate can hold with trivial data in a degree where the cohomology of the noncompact
Shimura varieties vanishes. The condition names no level: the multiplicity space
`W^i(πf) = Hom(πf^K, H^i(S_K(ℂ), 𝓕))` at a compact open `K` is zero when `πf^K = 0`, so a
statement about a level must supply a nonzero `K`-fixed vector of `πf` separately. -/
def IsCohomologicalAutomorphicFinitePart
    {L : Type} [Field L] [Algebra ℚ L] (j : L →+* ℂ)
    {V : Type*} [AddCommGroup V] [Module L V]
    (πf : Representation L D.rationalInvolution.FiniteAdelicPoints V)
    {W : Type*} [AddCommGroup W] [Module L W]
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W) (i : ℕ) : Prop :=
  letI : Algebra L ℂ := j.toAlgebra
  ∃ (Vinf : Type) (_ : AddCommGroup Vinf) (_ : Module ℂ Vinf)
    (ρinf : Representation ℂ (D.archimedeanCentralizer C) Vinf)
    (πinf : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Vinf),
    (D.archimedeanPair C).IsGKModule ρinf πinf ∧ IsIrreducibleGKModule ρinf πinf ∧
    (∃ Ψ : Vinf ⊗[ℂ] (ℂ ⊗[L] V) →ₗ[ℂ] D.automorphicForms C,
      Function.Injective Ψ ∧
      (∀ k : D.archimedeanCentralizer C,
        Ψ ∘ₗ (ρinf k).rTensor (ℂ ⊗[L] V) = D.automorphicKAction C k ∘ₗ Ψ) ∧
      (∀ x : D.complexLieAlgebra,
        Ψ ∘ₗ (πinf x).rTensor (ℂ ⊗[L] V) = D.automorphicLie C x ∘ₗ Ψ) ∧
      (∀ h : D.rationalInvolution.FiniteAdelicPoints,
        Ψ ∘ₗ ((πf h).baseChange ℂ).lTensor Vinf = D.automorphicFiniteAction C h ∘ₗ Ψ)) ∧
    Nontrivial ((D.archimedeanPair C).tensorCohomology ρinf πinf
      (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i)

end CentralSimpleUnitaryData

end Langlands.Shimura
