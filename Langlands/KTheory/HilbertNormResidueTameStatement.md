# Tame formula for the arithmetic Hilbert symbol

The module `Langlands.KTheory.HilbertNormResidueTameStatement` defines the
proposition `HilbertNormResidueTameStatement`. It expresses the arithmetic
Hilbert norm-residue symbol of a nonarchimedean local field, in the tame
case, through the tame symbol of the normalized discrete valuation. The file
states this formula and does not prove it.

## Statement

Let `F : Type u` be a nonarchimedean local field
(`IsNonarchimedeanLocalField F`) with residue field \(k\) (`𝓀[F]`) of
order \(q\) (`Nat.card 𝓀[F]`). Let \(n\) be a positive natural number
(`NeZero n`) that is invertible in \(k\) (`hn : (n : 𝓀[F]) ≠ 0`), and
suppose that \(F\) contains a primitive \(n\)-th root of unity
(`hζ : (primitiveRoots n F).Nonempty`). Then for all units `a b : Fˣ`

```
hilbertNormResidue hζ a b =
  tameResiduePower hn hζ
    ((Units.map (discreteResidueEquiv F).toMonoidHom
      (tameSymbol (discreteLocalValuation F) a b))⁻¹)
```

in `rootsOfUnity n F`.

- The left side is the pairing `hilbertNormResidue` of the module
  `Langlands.KTheory.HilbertNormResidue`. Its value is \(\sigma(\beta)/\beta\),
  where \(\beta\) is an \(n\)-th root of \(b\) in the radical splitting field
  \(R\) of \(X^n - b\) and \(\sigma\) is the arithmetic Artin automorphism
  `arithmeticFiniteArtin F R a` of \(a\). In the arithmetic normalization a
  uniformizer acts on an unramified extension by the arithmetic Frobenius
  (`algebraMap_hilbertNormResidue_uniformizer`).
- `tameSymbol (discreteLocalValuation F) a b`, from the module
  `Langlands.KTheory.TameSymbol`, is the reduction of the signed quotient
  \((-1)^{v(a)v(b)} a^{v(b)} b^{-v(a)}\). This quotient is a unit of the
  valuation ring of the normalized valuation `discreteLocalValuation F`, and
  the tame symbol lies in the units of the residue field of that valuation
  ring. Here \(v\) is `valuationOrder (discreteLocalValuation F)`, the
  negative of the logarithm of `discreteLocalValuation F`. It is positive
  exactly on the elements of valuation less than one, and a uniformizer has
  order one.
- `discreteResidueEquiv F`, from the module
  `Langlands.KTheory.HilbertTameResidue`, identifies that residue field with
  \(k\). `Units.map` applies it to units. The inverse is then taken in
  \(k^\times\).
- `tameResiduePower hn hζ : 𝓀[F]ˣ →* rootsOfUnity n F`, from the same module,
  sends \(z\) to the \(n\)-th root of unity of \(F\) whose reduction is
  \(z^{(q-1)/n}\) (`rootsOfUnityReduction_tameResiduePower`).

Reduction is injective on the \(n\)-th roots of unity of \(F\)
(`rootsOfUnityReduction_injective`). The statement is therefore equivalent
to the congruence
\[
(a,b)_n \equiv \big((-1)^{v(a)v(b)} a^{v(b)} b^{-v(a)}\big)^{-(q-1)/n}
\pmod{\mathfrak p_F}
\]
for all \(a,b \in F^\times\), where \((a,b)_n\) is `hilbertNormResidue hζ a b`
and \(\mathfrak p_F\) is the maximal ideal of the valuation ring.

## Scope

- The hypotheses `hn` and `hζ` are propositions, so the values of both
  sides do not depend on their proofs. Together they give \(n \mid q-1\)
  (`rootDegree_dvd_residueCard_sub_one`), which makes the exponent
  \((q-1)/n\) exact.
- The formula covers all pairs of units of \(F\), including pairs in which
  both arguments have nonzero valuation.
- `tameResiduePower hn hζ` is a homomorphism. Taking the inverse in
  \(k^\times\) before it or in `rootsOfUnity n F` after it gives the same
  value.
- The field is quantified over an arbitrary universe `u`. The definitions
  `hilbertNormResidue`, `tameSymbol`, `discreteResidueEquiv` and
  `tameResiduePower` are universe-polymorphic and are used at this universe.

## Origin

The tame symbol is the one of Milnor, *Introduction to Algebraic K-Theory*
(1971), Lemma 11.5 (printed p. 98, PDF p. 102):
\(\partial_v(x,y) = (-1)^{v(x)v(y)} x^{v(y)} / y^{v(x)} \bmod \mathfrak p\).
Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*
(Astérisque 398, 2018), §4.1 (printed p. 207, PDF p. 225 of the retained
volume), uses the same signed quotient for the tame pushout.

The Hilbert symbol is the pairing of Milnor's Remarks 15.9–15.10 (printed
pp. 151–152, PDF pp. 153–154). Remark 15.10 combines the Kummer
identification \(\sigma \mapsto (\beta \mapsto \sigma(\sqrt[n]{\beta})/\sqrt[n]{\beta})\)
with the norm-residue isomorphism of local class field theory. Remark 15.9
takes the Frobenius automorphism that induces \(e \mapsto e^q\) on the
residue field. `hilbertNormResidue` follows this order of the arguments,
with the arithmetic Artin map.

Neukirch, *Algebraic Number Theory* (1999), Chapter V, Proposition 3.1
(printed p. 333, PDF p. 346) defines the Hilbert symbol by
\((a, K(\sqrt[n]{b})|K)\sqrt[n]{b} = (a,b)\sqrt[n]{b}\), with the same
order of arguments and a prime element acting by the Frobenius
automorphism. Proposition 3.4 (printed p. 335, PDF p. 348) states the tame formula
\((a,b) = \omega\big((-1)^{\alpha\beta} b^{\alpha}/a^{\beta}\big)^{(q-1)/n}\),
where \(\alpha = v(a)\) and \(\beta = v(b)\). For a unit \(u\) of the
valuation ring, \(\omega(u)\) is the unique \((q-1)\)-th root of unity
congruent to \(u\) modulo the maximal ideal (printed p. 335, PDF p. 348).
Reduction maps \(\mu_{q-1}\) isomorphically onto \(k^\times\), and Neukirch's
proof uses this injectivity (printed p. 336, PDF p. 349). The power
\(\omega(u)^{(q-1)/n}\) is therefore the unique \(n\)-th root of unity of \(F\)
with reduction \(\bar u^{(q-1)/n}\), which is the value of
`tameResiduePower` at \(\bar u\). The element
\((-1)^{\alpha\beta} b^{\alpha}/a^{\beta}\) is the inverse of Milnor's signed
quotient, and this gives the inverse in the statement.

The sign can be checked on generators, since both sides are bimultiplicative
and \(F^\times\) is generated by a uniformizer \(\pi\) and the units of the
valuation ring. Let \(u\) be such a unit and let \(\gamma^n = u\). The
extension \(F(\gamma)/F\) is unramified, because \(n\) is invertible in
\(k\). The arithmetic Frobenius \(\varphi\) satisfies
\(\varphi(\gamma) \equiv \gamma^q\), so the reduction of \((\pi,u)_n\) is
\(\bar\gamma^{\,q-1} = \bar u^{(q-1)/n}\). The tame symbol of \((\pi,u)\) is
\(\bar u^{-1}\), and `tameResiduePower` sends its inverse \(\bar u\) to the
root of unity with reduction \(\bar u^{(q-1)/n}\). The remaining generators
agree in the same way: \((u,\pi)_n = (\pi,u)_n^{-1}\) and the tame symbol of
\((u,\pi)\) is \(\bar u\); \((\pi,\pi)_n = (\pi,-1)_n\) and the tame symbol
of \((\pi,\pi)\) is \(-1\); both sides are trivial on two units.

The registered sources are `milnor-1971-introduction-algebraic-k-theory`,
`gan-gao-2018-langlands-weissman-program` and
`neukirch-1999-algebraic-number-theory`.

## Dependencies

- `Langlands.KTheory.HilbertNormResidue` provides `hilbertNormResidue`.
- `Langlands.KTheory.TameSymbol` provides `tameSymbol`.
- `Langlands.KTheory.HilbertTameResidue` provides `discreteResidueEquiv` and
  `tameResiduePower`.
- `discreteLocalValuation` is defined in
  `Langlands.ClassFieldTheory.Local.LocalFieldOrder`, which
  `Langlands.KTheory.HilbertTameResidue` imports.
