# Existence and uniqueness of the spherical Hecke homomorphism of unramified induction

Module `Langlands.BaseChange.UnramifiedInductionHeckeHomStatement`.
`Langlands.BaseChange.UnramifiedInductionHeckeHomStatement.{u, v}` is a proposition-valued
definition. This module states it; it neither proves nor assumes it.

## Statement

The module makes the Library's canonical structures on `PadicField`s and on `GL_n` local
instances, as `Langlands.BaseChange.UnramifiedInductionHecke` does, so that the spherical
Hecke algebras are the Library's own.

For every prime `p` with `[Fact p.Prime]`, every `F : PadicField.{u} p`, every
`E : PadicField.{v} p` and all `d rG rH : ℕ` with `rG + 1 = (rH + 1) * d`, there is exactly
one (`∃!`) complex algebra homomorphism
`b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH` with
`IsUnramifiedInductionHeckeHom F E d rG rH b` (module
`Langlands.BaseChange.UnramifiedInductionHecke`): whenever
`∏_i (1 - s_i X) = ∏_j (1 - t_j X^d)` for Satake parameters `s` of `GL_{rG+1}(F)` and `t` of
`GL_{rH+1}(E)`, the Satake character of `E` at `t` composed with `b` is the Satake character
of `F` at `s`; in terms of Satake transforms, `S_H(b φ)(t) = S_G(φ)(s)`.

The hypothesis `rG + 1 = (rH + 1) * d` excludes `d = 0`. Without it no `s` is related to any
`t` (the two sides of the identity have degrees `rG + 1` and `(rH + 1) d`), so every
algebra homomorphism would satisfy the condition and uniqueness would fail. No other relation
between `E` and `F` than the common prime `p` is assumed.

## Source

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental* (1991), source ID
`waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental` (PDF page = printed page
− 851): II 3, printed p. 857, defines `b̂` on the symmetric Laurent polynomials by
`X_{ir+j} ↦ ε(ϖ)^j Y_{i+1}^{1/r}` ("on vérifie que cet homomorphisme se restreint aux
invariants par `𝔖_n` en un homomorphisme `b̂` dont l'image est bien dans l'algèbre voulue")
and `b` by `(b f)^ = b̂(f^)` through the Satake isomorphisms of I 5 (printed p. 854). See
the Markdown of `Langlands.BaseChange.UnramifiedInductionHecke` for how this matches the
definition. Henniart–Herb (1995), source ID `henniart-herb-1995-induction`, 7.8 (printed
p. 170), use this `b`.

Derivation (provenance: derived from this source). Write `n = rG + 1`, `m = rH + 1`, so
`n = m d`.

- Existence. Comparing coefficients of `∏_i (1 - s_i X) = ∏_j (1 - t_j X^d)` gives
  `e_{dk}(s) = (-1)^{k(d-1)} e_k(t)` for `0 ≤ k ≤ m` and `e_l(s) = 0` for `d ∤ l`. The ring
  `ℂ[X_1^{±1}, …, X_n^{±1}]^{𝔖_n}` is the polynomial ring in `e_1, …, e_n` with `e_n`
  inverted; sending `e_{dk}` to `(-1)^{k(d-1)} e_k(Y)` and the other `e_l` to `0` sends `e_n`
  to `± e_m(Y)`, a unit, so it defines an algebra homomorphism `b̂` to
  `ℂ[Y_1^{±1}, …, Y_m^{±1}]^{𝔖_m}` (this is Waldspurger's `b̂`). Then
  `b = S_H^{-1} ∘ b̂ ∘ S_G` is an algebra homomorphism, which uses the surjectivity of the
  Satake transform `S_H` of `GL_m(E)`; evaluating at `t` gives the defining identity.
- Uniqueness. Every `t : Eigenvalues m` has a related `s` (the multiset of the `d`-th roots of
  its entries). If `b` and `b'` both satisfy the condition, then for every `t`, with `ωE` the
  Satake character of `E` at `t` and `ωF` that of `F` at a related `s` (both exist by
  `Langlands.BaseChange.SatakeCharacterStatement`, part (a)),
  `ωE (b φ) = ωF φ = ωE (b' φ)`, so `b φ = b' φ` by part (b) of that statement.

The Library's `Langlands.BaseChange.UnramifiedBaseChangeHom` proves the analogous existence
and uniqueness for unramified base change (`UnramifiedBaseChangeHomStatement`).
