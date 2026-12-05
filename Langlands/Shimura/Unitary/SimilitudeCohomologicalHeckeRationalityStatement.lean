import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.Shimura.LevelHecke
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Rational Hecke structures on cohomological finite parts of the Harris similitude group

Let `GG` be the similitude group of `σ = D.rationalInvolution` for a central simple unitary
datum `D` that is a division algebra (`D.IsDivision`), with Harris charts `C` and archimedean
pair `(𝔤, K_∞) = D.archimedeanPair C`. This file states that for a cohomological automorphic
representation `π_∞ ⊗ π_f` of `GG`, with coefficients an absolutely irreducible algebraic
representation `ρ₀` of `GG ×_ℚ K₀` over a number field `K₀ ⊆ ℂ`, the space `π_f^U` of fixed
vectors under any compact open subgroup `U ⊆ GG(𝔸_f)` embeds, compatibly with the double coset
operators `[U g U]`, into the scalar extension `ℂ ⊗_{K₀} M` of a finite-dimensional
`K₀`-vector space `M` carrying `K₀`-linear operators `T g`
(`SimilitudeCohomologicalHeckeRationalityStatement`).

The intended `M` comes from Betti cohomology with `K₀`-coefficients. At sufficiently small
levels `U'` the representation `ρ₀` defines a local system of `K₀`-vector spaces on the Shimura
variety `S_{U'}` (Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties* (1992), printed pp. 654–655). `GG(𝔸_f)` acts `K₀`-linearly on the direct limit
`H^i(S̃, 𝒱_{K₀})` of these cohomology groups, which is the `E`-rationality of Betti cohomology
and of the Hecke correspondences in Clozel, *Motifs et formes automorphes* (1990), printed
p. 122. Take `M` to be its `U`-invariants, which is `H^i(S_{U'}, 𝒱_{K₀})^{U/U'}` for a
sufficiently small open normal `U' ⊆ U` and so is finite-dimensional, and take `T g` to be
`∑_{k ∈ U / (U ∩ g U g⁻¹)} k g`. The embedding of `π_f^U` comes from Matsushima's formula
applied to the automorphic forms on which the split central scalars in `K_∞` act by the
character inverse to their action on the coefficients. When `A` is a division algebra these
forms, twisted to be invariant under the split centre, live on a compact quotient. Their
`K_∞`-finite part is then a direct sum of irreducibles, so `π_∞ ⊗ π_f` is a direct summand and
a nonzero class in `H^i(𝔤, K_∞; π_∞ ⊗ ξ)` gives a Hecke-equivariant embedding of `π_f^U`. The
file states the result and does not prove it. See
`SimilitudeCohomologicalHeckeRationalityStatement.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField _root_.Algebra

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Archimedean

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- **Rational Hecke structures on cohomological finite parts** (the rationality of Betti
cohomology and Hecke correspondences in Clozel 1990, printed p. 122, used in the proof of
Proposition 3.16, printed pp. 122–123). Let `D` be a division algebra (`D.IsDivision`), `K₀` a
number field with an embedding `j₀ : K₀ → ℂ`, and `ρ₀` an absolutely irreducible algebraic
representation of `GG ×_ℚ K₀` on a finite-dimensional `K₀`-vector space `W`. Let `(ρ_∞, π_∞)`
be an irreducible `(𝔤, K_∞)`-module for `D.archimedeanPair C` on `V_∞ : Type`, `π_f` an
irreducible admissible representation of `GG(𝔸_f)` on a complex vector space `V_f : Type`, and
`Ξ : V_∞ ⊗_ℂ V_f → 𝒜(GG)` an injective linear map into the automorphic forms intertwining
`ρ_∞(k) ⊗ 1`, `π_∞(x) ⊗ 1` and `1 ⊗ π_f(h)` with right translation by `k ∈ K_∞`, its
derivative at `x ∈ 𝔤_ℂ`, and right translation by `h ∈ GG(𝔸_f)`. If for some degree `i` the
relative cohomology `H^i(𝔤, K_∞; π_∞ ⊗ ξ)`, `ξ = ℂ ⊗_{K₀,j₀} W`, is nonzero, then for every
compact open subgroup `U ⊆ GG(𝔸_f)` there are a finite-dimensional `K₀`-vector space `M`,
`K₀`-linear operators `T g` on `M` for `g ∈ GG(𝔸_f)`, and an injective complex linear map
`ι : π_f^U → ℂ ⊗_{K₀,j₀} M` with `ι([U g U] v) = (1 ⊗ T g)(ι v)` for all `g` and `v ∈ π_f^U`. -/
def SimilitudeCohomologicalHeckeRationalityStatement : Prop :=
  D.IsDivision →
  ∀ {K₀ : Type} [Field K₀] [NumberField K₀] (j₀ : K₀ →+* ℂ)
    {W : Type} [AddCommGroup W] [Module K₀ W] [Module.Finite K₀ W]
    (ρ₀ : (D.rationalInvolution.baseChange K₀).AlgebraicRepresentation W),
    Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ₀.act (AlgebraicClosure K₀))) →
  ∀ (Vinf : Type) [AddCommGroup Vinf] [Module ℂ Vinf]
    (ρinf : Representation ℂ (D.archimedeanCentralizer C) Vinf)
    (πinf : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Vinf),
    (D.archimedeanPair C).IsGKModule ρinf πinf → IsIrreducibleGKModule ρinf πinf →
  ∀ (Vf : Type) [AddCommGroup Vf] [Module ℂ Vf]
    (πf : Representation ℂ D.rationalInvolution.FiniteAdelicPoints Vf),
    πf.IsIrreducible → Langlands.IsAdmissible πf →
  ∀ Ξ : Vinf ⊗[ℂ] Vf →ₗ[ℂ] D.automorphicForms C, Function.Injective Ξ →
    (∀ k : D.archimedeanCentralizer C,
      Ξ ∘ₗ (ρinf k).rTensor Vf = D.automorphicKAction C k ∘ₗ Ξ) →
    (∀ x : D.complexLieAlgebra, Ξ ∘ₗ (πinf x).rTensor Vf = D.automorphicLie C x ∘ₗ Ξ) →
    (∀ h : D.rationalInvolution.FiniteAdelicPoints,
      Ξ ∘ₗ (πf h).lTensor Vinf = D.automorphicFiniteAction C h ∘ₗ Ξ) →
  ∀ i : ℕ,
    (letI : Algebra K₀ ℂ := j₀.toAlgebra
     Nontrivial ((D.archimedeanPair C).tensorCohomology ρinf πinf
      (D.coefficientKRepresentation C ρ₀) (D.coefficientLie ρ₀) i)) →
  haveI : Module.Finite ℚ A := D.finite_rat
  ∀ U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
    letI : Algebra K₀ ℂ := j₀.toAlgebra
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module K₀ M) (_ : Module.Finite K₀ M)
      (T : D.rationalInvolution.FiniteAdelicPoints → Module.End K₀ M)
      (ι : fixedVectors πf U.subgroup →ₗ[ℂ] ℂ ⊗[K₀] M),
      Function.Injective ι ∧
      ∀ (g : D.rationalInvolution.FiniteAdelicPoints) (v : fixedVectors πf U.subgroup),
        ι (LevelHecke.heckeOperator πf U U g v) = (T g).baseChange ℂ (ι v)

end CentralSimpleUnitaryData

end Langlands.Shimura
