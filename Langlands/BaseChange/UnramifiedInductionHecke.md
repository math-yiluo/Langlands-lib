# The spherical Hecke homomorphism of unramified automorphic induction

Module `Langlands.BaseChange.UnramifiedInductionHecke`. It contains one Prop-valued
definition, `IsUnramifiedInductionHeckeHom`, after Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental* (1991), II 3 (printed p. 857),
and Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)*
(1995), 7.8 (printed p. 170).

## Setting

`p` is a prime (`[Fact p.Prime]`), `F : PadicField.{u} p` and `E : PadicField.{v} p` are the
Library's finite extensions of `ℚ_p` (in independent universes), and `d rG rH : ℕ`. The
groups are `G = GL_{rG+1}(F)` and `H = GL_{rH+1}(E)`. As in
`Langlands.BaseChange.UnramifiedHecke`, the module makes the Library's canonical topology,
valuative relation and local-field structure of each `PadicField`, and the canonical
topology, topological-group, Hausdorff, Borel measurable and Borel space structures on
`GL_n`, local instances; it uses for this the declarations `heckeFieldTopology`, …,
`heckeGeneralLinearBorel` of `Langlands/Representation/Unramified/HeckeOperators.lean`
(`attribute [local instance]`), so that `SphericalHeckeAlgebra F rG` and
`SphericalHeckeAlgebra E rH` are the Library's own spherical Hecke algebras.

Library objects used (none is redefined):

- `SphericalHeckeAlgebra F r`: the complex algebra of compactly supported
  `GL_{r+1}(O_F)`-bi-invariant functions on `GL_{r+1}(F)` under convolution for the Haar
  measure giving `GL_{r+1}(O_F)` mass one (Waldspurger's `𝓗_G`, with the measure of I 2).
- `Eigenvalues n = Sym ℂˣ n`, the Satake parameters, and
  `Eigenvalues.eulerPolynomial s = ∏_i (1 - s_i X)` (`Langlands.Unramified`).
- `IsSatakeCharacter F r s ω` (`Langlands.BaseChange.UnramifiedHecke`): the algebra
  homomorphism `ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ` takes on the characteristic function
  of `K ϖ^{(i)} K` the value `q^{i(r+1-i)/2} e_i(s)`; it is the character `φ ↦ S_F(φ)(s)`,
  `S_F` the Satake transform normalized by `δ^{1/2}`.
- `Polynomial.expand ℂ d` (Mathlib): the substitution `X ↦ X^d`.

## Definition

`IsUnramifiedInductionHeckeHom F E d rG rH b`, for an algebra homomorphism
`b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH`: for all
`s : Eigenvalues (rG + 1)`, `t : Eigenvalues (rH + 1)` and all algebra homomorphisms
`ωF : SphericalHeckeAlgebra F rG →ₐ[ℂ] ℂ`, `ωE : SphericalHeckeAlgebra E rH →ₐ[ℂ] ℂ`, if

    eulerPolynomial s = expand d (eulerPolynomial t),   i.e.   ∏_i (1 - s_i X) = ∏_j (1 - t_j X^d),

and `IsSatakeCharacter F rG s ωF` and `IsSatakeCharacter E rH t ωE`, then `ωE.comp b = ωF`.
In terms of Satake transforms: `S_H(b φ)(t) = S_G(φ)(s)` whenever `s` and `t` are so related.

### The relation between the parameters

For nonzero complex numbers, `∏_i (1 - s_i X) = ∏_j (1 - t_j X^d)` says that the multiset
`s` is the multiset of all `d`-th roots of all entries of `t`: each `1 - t_j X^d` is the
product of the `1 - ζ^k τ_j X`, `0 ≤ k < d`, where `τ_j^d = t_j` and `ζ` is a primitive
`d`-th root of unity, and a polynomial with constant coefficient one determines the multiset
of inverses of its roots. It forces `rG + 1 = (rH + 1) d` (compare degrees; the entries of
`s` and `t` are nonzero). For `d = 1` it says `s = t`.

## How this matches the sources

- Waldspurger II 3 (printed p. 857) defines, for `n = rG + 1 = m r` (`m = rH + 1`, his `r` is
  `d` here), the homomorphism
  `b̂ : ℂ[X_1^{±1}, …, X_n^{±1}]^{𝔖_n} → ℂ[Y_1^{±1}, …, Y_m^{±1}]^{𝔖_m}` as the restriction
  to symmetric polynomials of `X_{ir+j} ↦ ε(ϖ)^j Y_{i+1}^{1/r}` (`0 ≤ i < m`, `1 ≤ j ≤ r`),
  `ε(ϖ)` a primitive `r`-th root of unity, and `b : 𝓗_G → 𝓗_H` by `(b f)^ = b̂ (f^)`, `^`
  the Satake transform of I 5. Evaluating at `Y = t`: for each `i`, the `r` values
  `ε(ϖ)^j t_{i+1}^{1/r}` are the `r`-th roots of `t_{i+1}`, so `(b f)^(t) = f^(s)` with `s`
  as above. The choice of the roots `t_{i+1}^{1/r}` does not matter on symmetric
  polynomials. Waldspurger's constant term (I 3, printed p. 854) carries the factor
  `δ_P^{1/2}`, so his Satake transform is normalized as the Library's (up to the sign
  convention `X^{±ν}` discussed below). So Waldspurger's `b` satisfies
  `IsUnramifiedInductionHeckeHom`.
- Henniart–Herb 7.8 (printed p. 170) use Waldspurger's `b` at the inert unramified places,
  and in the proof of Lemma 8.13 (printed p. 179) they identify the homomorphism of Hecke
  algebras with the one dual to the induction from `W_E` to `W_F` of unramified Langlands
  parameters. If `χ` is the unramified character of `W_E` with `χ(Frob_E) = t_j` and `E/F`
  is unramified of degree `d`, then `Frob_E = Frob_F^d` and the eigenvalues of `Frob_F` on
  `Ind_{W_E}^{W_F} χ` are the `d`-th roots of `t_j`; this is the relation above, with the
  unitary (`δ^{1/2}`) normalization of the Satake parameters, which is the Library's.
- Normalization. Replacing the Satake transform by the one sending `ϖ^ν A_0(O)` to `X^{-ν}`
  replaces every Satake character at `s` by the one at `s^{-1}` (entrywise inverse). The
  relation is symmetric under this change: `s` is the multiset of `d`-th roots of `t` if and
  only if `s^{-1}` is that of `t^{-1}`. So the definition does not depend on this choice.
- Characters instead of transforms. As for `IsUnramifiedBaseChangeHom` (module
  `Langlands.BaseChange.UnramifiedHecke`), this module characterizes the map through
  `IsSatakeCharacter`. When `rG + 1 = (rH + 1) * d`, every `t` has a related `s`. Existence
  and separation of the characters (`Langlands.BaseChange.satakeCharacter`) then give at
  most one `b`. `Langlands.BaseChange.UnramifiedInductionHeckeHomStatement` states existence
  and uniqueness under this rank condition.
- No relation between `E` and `F` is assumed in the definition: `E` need not be an
  extension of `F`, and `d` is only a number. In the fundamental lemma, `E/F` is unramified
  of degree `d`.

## Sources

- Waldspurger (1991), source ID `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`
  (PDF page = printed page − 851): Introduction, printed p. 852 (the setting `G = GL(mr, F)`,
  `H = GL(m, E)`, `E/F` unramified of degree `r`, and the formula for `b̂`); I 3 and I 5,
  printed p. 854 (the constant term `f_P(l) = δ_P(l)^{1/2} ∫ f(k⁻¹ l u k) du dk` and the
  Satake isomorphism `𝓗_K ≅ ℂ[X_1^{±1}, …, X_n^{±1}]^{𝔖_n}`); II 3, printed p. 857
  (definition of `b̂` and `b`).
- Henniart–Herb (1995), source ID `henniart-herb-1995-induction` (printed page = PDF page
  + 130): 7.8, printed p. 170 (the fundamental lemma at unramified places and the Hecke
  homomorphism `b_v`); proof of Lemma 8.13, printed p. 179 (`b_v` and induction of
  unramified parameters).
