# Supercuspidal representations of `GL_n` as real twists of unitarizable ones

`Langlands.AllField.SupercuspidalUnitaryTwistStatement.{u,r}` is a closed proposition
definition. It states that every irreducible supercuspidal smooth complex representation
`ρ` of `GL_n(F)`, `n > 0`, over a nonarchimedean local field `F` is isomorphic to
`ρ₀ ⊗ |det|_F^s` for some irreducible, supercuspidal, unitarizable smooth representation
`ρ₀` and some real number `s`. The file provides no proof.

## Quantifiers and hypotheses

The statement quantifies over every field `F : Type u` and every
`T : LocalFieldData F`, the Library's package of a topology, a valuation and a
nonarchimedean local-field certificate on `F`. It installs `T.topology` on `F` with
`letI`; the topology on `GeneralLinear n F` is the one the existing instances derive from
it, and smoothness, admissibility and supercuspidality refer to that topology. It then
quantifies over every rank `n` with `0 < n` and every bundled smooth representation
`ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n F)`, whose carrier lies in the universe `r`.

There are exactly two hypotheses on `ρ`:

- `ρ.IsIrreducible`, algebraic irreducibility of `ρ.representation` (the
  subrepresentation lattice is a simple order);
- `GeneralLinear.IsSupercuspidal ρ.representation`, which is admissibility together with
  vanishing Jacquet coinvariants for the conjugated unipotent radical of every proper
  ordered block parabolic and every conjugating element.

## Conclusion

The conclusion provides `ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear n F)` with carrier in the
same universe and `s : ℝ` such that

- `ρ₀.IsIrreducible`;
- `GeneralLinear.IsSupercuspidal ρ₀.representation`;
- `IsUnitarizable ρ₀.representation`, that is `Nonempty (InvariantPositiveForm _)`: a
  positive definite Hermitian form on the carrier of `ρ₀` preserved by every operator
  `ρ₀ g` (no completeness is asserted);
- a `ℂ`-linear isomorphism `e` from the carrier of `ρ₀` to that of `ρ` with
  `ρ g (e v) = |det g|_F^s • e (ρ₀ g v)` for all `g` and `v`.

Here `|det g|_F` is `T.determinantNorm n g`, the absolute value of the determinant for the
residue-normalized absolute value `T.normalizedAbs` (`|x|_F = q^(-ord x)`), and the scalar
is its real `s`-th power viewed in `ℂ`. So `ρ ≅ ρ₀ ⊗ |det|_F^s` with the exponent sign `+s`.
The statement asserts neither uniqueness of `ρ₀` or `s` nor a sign of `s`.

## Provenance (internal derived form)

This is a standard fact: an irreducible supercuspidal representation has a central
character, a real power of `|det|_F` makes it unitary, and an irreducible supercuspidal
representation with unitary central character is unitary, since its matrix coefficients are
compactly supported modulo the centre. The Library records this route in
`Langlands.SupercuspidalRealUnitarizationStatement`, following Casselman, *Introduction to
the theory of admissible representations of p-adic reductive groups* (draft of
1 May 1995), Lemma 5.2.5 and Corollary 5.2.3. Its all-field form
`Langlands.AllFieldBZ.SupercuspidalRealUnitarizationStatement` gives, for every
nonarchimedean local field, a real `t` such that the twist of `ρ` by `|det|_F^t` on the same
carrier is unitarizable.

The present proposition restates that fact as an isomorphism `ρ ≅ ρ₀ ⊗ |det|_F^s` with
`ρ₀` a bundled smooth representation that is again irreducible and supercuspidal, so
`s = -t`. This is the form used in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, proof of Lemma 7.2.3 (p. 125), where the general linear factor of a
supercuspidal constituent of a Jacquet module is written as `ρ₁|·|_E^{-x}` with `ρ₁`
bounded and `x` real.
