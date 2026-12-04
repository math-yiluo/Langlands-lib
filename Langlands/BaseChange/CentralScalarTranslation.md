# Translation by central scalars

The module `Langlands.BaseChange.CentralScalarTranslation` (namespace `Langlands.BaseChange`)
proves three facts about multiplying by a scalar: one for local twisted character values, two
for matrices over a cyclic extension. None of them involves a lift between representations.

## Statements

- `HasTwistedCharacterValue.leftTranslate_of_scalar`. Let `G` be a Hausdorff, locally compact,
  totally disconnected topological group and `ρ` an admissible complex representation of `G`
  on `V`, with a linear endomorphism `A` of `V`. Suppose `ρ` has the twisted character value `b`
  at `g`, that is, `HasTwistedCharacterValue ρ hρ A g b`: for every Haar measure `μ`, the
  twisted distribution `f ↦ tr(ρ(f) ∘ A)` equals `b · ∫ f dμ` on test functions supported in
  some open neighbourhood of `g`. If `a ∈ G` acts on `V` as the scalar `d`, then `ρ` has the
  twisted character value `d · b` at `a g`.
- `IsNormAssociated.scalar_mul`. Let `E/F` be a field extension with `IsCyclicAlgebra σ l`,
  so that `E` has dimension `l` over `F`, `σ` has order `l` and the elements fixed by `σ` are
  those of `F`. If `δ ∈ GL_n(E)` and `γ ∈ GL_n(F)` are associated
  (`IsNormAssociated σ l δ γ`: the cyclic norm `δ · δ^σ ⋯ δ^{σ^{l-1}}` is conjugate in
  `GL_n(E)` to the image of `γ`), then for every unit `z` of `E` the matrix `z I · δ` is
  associated with `N_{E/F}(z) I · γ`.
- `isRegularSemisimple_scalar_mul`. For a field `F`, if `γ ∈ GL_n(F)` is regular semisimple,
  meaning that its characteristic polynomial is separable, then so is `z I · γ` for every unit
  `z` of `F`.

## Proofs

For the character value, translating a test function on the left by `a` multiplies its
integrated action by `ρ(a)`, which is the scalar `d` (`Hecke.integratedAction_leftTranslate`).
The finite-rank trace therefore scales the twisted distribution of the translated test by `d`.
Given the open neighbourhood `U` of `g` from the hypothesis, the open neighbourhood `a U` of
`a g` works. A test `f` supported in `a U` is the left translate by `a` of a test supported in
`U`, and left invariance of the Haar measure keeps the integral of `f` unchanged
(`integral_mul_left_eq_self`).

For the association, a private lemma shows by induction on `l` (`cyclicNorm_succ`) that the
cyclic norm of `z I · δ` is `(z · σ(z) ⋯ σ^{l-1}(z)) I` times the cyclic norm of `δ`. The
scalar matrix commutes with every matrix. Applied in `GL_1(E)`, the Library theorem
`IsCyclicAlgebra.determinant_cyclicNorm` identifies the product `z · σ(z) ⋯ σ^{l-1}(z)` with
the image of `N_{E/F}(z)`. The base change of a scalar matrix is the scalar matrix of the image,
so the original conjugating matrix also associates the scaled pair.

For regular semisimplicity, write `M` for the matrix of `γ` and `q = z⁻¹ X`. The characteristic
matrix of `z M` is `z` times the image of the characteristic matrix of `M` under `X ↦ q`.
Taking determinants gives `χ_{zM}(X) = z^n · χ_M(q)`. By the chain rule, the derivative of
`χ_M(q)` is `z⁻¹ · χ_M'(q)`. The units `z^n` and `z⁻¹` do not affect coprimality, and
coprimality of `χ_M` with its derivative is preserved by substituting `q`.

## Sources

The scalar translation of character values and the scaling of associated pairs are the steps
used for central characters in G. Henniart and B. Lemaire, *Changement de base et induction
automorphe pour GL(n) en caractéristique non nulle*, Mémoires de la Société Mathématique de
France 124 (2011), II.2.9 Remark (3), printed p. 70, literature ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`. The notion of
associated elements follows I.1.2 of the same memoir. This module proves the translation and
scaling steps as general facts. The separability argument is elementary polynomial algebra.
