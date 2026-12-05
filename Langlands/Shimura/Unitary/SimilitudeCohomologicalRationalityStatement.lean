import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Rationality of cohomological finite parts of the Harris similitude group

Let `GG` be the similitude group of `σ = D.rationalInvolution` for a central simple unitary
datum `D` of degree `n` over the CM field `F` that is a division algebra (`D.IsDivision`), with
Harris charts `C` and archimedean pair `(𝔤, K_∞) = D.archimedeanPair C` (module
`Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`). This file states that the finite part
of a cohomological automorphic representation of `GG` is defined over a number field
(`SimilitudeCohomologicalRationalityStatement`).

Precisely: let `ρ₀` be an absolutely irreducible algebraic representation of `GG ×_ℚ K₀` on a
finite-dimensional `K₀`-vector space `W`, for a number field `K₀` with an embedding
`j₀ : K₀ → ℂ`; let `(ρ_∞, π_∞)` be an irreducible `(𝔤, K_∞)`-module and `π_f` an irreducible
admissible complex representation of `GG(𝔸_f)` such that `π_∞ ⊗ π_f` embeds into the
automorphic forms `𝒜(GG)` compatibly with `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`. If
`H^i(𝔤, K_∞; π_∞ ⊗ (ℂ ⊗_{K₀,j₀} W)) ≠ 0` for some `i`, then there are a number field `K`, an
embedding `ι : K₀ → K` and an embedding `j : K → ℂ` with `j ∘ ι = j₀`, and a representation
`π_K` of `GG(𝔸_f)` on a `K`-vector space `V` with `ℂ ⊗_{K,j} V ≅ π_f`.

This is the form, for the group of Kottwitz and Harris, of the rationality used by Clozel
(*Représentations galoisiennes associées aux représentations automorphes autoduales de
`GL(n)`*, Publ. Math. IHÉS 73 (1991), printed p. 134, after (5.5)), who cites the
Drinfeld–Manin argument of Clozel, *Motifs et formes automorphes* (1990), Proposition 3.16,
printed pp. 122–123. The file states the result and does not prove it. See
`SimilitudeCohomologicalRationalityStatement.md`.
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

/-- **Rationality of cohomological finite parts** (Clozel 1991, printed p. 134, after (5.5),
citing Clozel 1990, Proposition 3.16). Let `D` be a division algebra (`D.IsDivision`). Let
`K₀` be a number field with an embedding `j₀ : K₀ → ℂ`, and `ρ₀` an algebraic
representation of `GG ×_ℚ K₀` on a finite-dimensional `K₀`-vector space `W` that is
absolutely irreducible (irreducible over an algebraic closure of `K₀`). Let `(ρ_∞, π_∞)` be an
irreducible `(𝔤, K_∞)`-module for `D.archimedeanPair C` on `V_∞ : Type`, and `π_f` an
irreducible admissible representation of `GG(𝔸_f)` on a complex vector space `V_f : Type`.
Let `Ξ : V_∞ ⊗_ℂ V_f → 𝒜(GG)` be an injective linear map into the automorphic forms that
intertwines `ρ_∞(k) ⊗ 1` with right translation by `k ∈ K_∞`, `π_∞(x) ⊗ 1` with the
derivative `R(x)` of right translation for `x ∈ 𝔤_ℂ`, and `1 ⊗ π_f(h)` with right translation
by `h ∈ GG(𝔸_f)`. If for some degree `i` the relative cohomology `H^i(𝔤, K_∞; π_∞ ⊗ ξ)` with
`ξ = ℂ ⊗_{K₀,j₀} W` (actions `D.coefficientKRepresentation C ρ₀`, `D.coefficientLie ρ₀`) is
nonzero, then there are a number field `K` with embeddings `ι : K₀ → K` and `j : K → ℂ`
such that `j ∘ ι = j₀`, a representation `π_K` of `GG(𝔸_f)` on a `K`-vector space `V`, and a
complex linear isomorphism `e : ℂ ⊗_{K,j} V ≃ V_f` with `e ∘ (1 ⊗ π_K(h)) = π_f(h) ∘ e` for
every `h ∈ GG(𝔸_f)`. -/
def SimilitudeCohomologicalRationalityStatement : Prop :=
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
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K₀ →+* K) (j : K →+* ℂ),
    j.comp ι = j₀ ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (πK : Representation K D.rationalInvolution.FiniteAdelicPoints V),
      letI : Algebra K ℂ := j.toAlgebra
      ∃ e : ℂ ⊗[K] V ≃ₗ[ℂ] Vf,
        ∀ h : D.rationalInvolution.FiniteAdelicPoints,
          e.toLinearMap ∘ₗ (πK h).baseChange ℂ = πf h ∘ₗ e.toLinearMap

end CentralSimpleUnitaryData

end Langlands.Shimura
