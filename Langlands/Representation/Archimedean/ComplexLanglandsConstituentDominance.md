# Langlands exponent dominance for constituents of complex standard modules

The module states `ComplexLanglandsConstituentDominanceStatement`, the comparison of
Langlands exponents between a complex standard module and its irreducible
subquotients. The file states the comparison and does not prove it.

## Statement

Let `ds` and `es` be lists of `n` complex characters
\(z \mapsto (z/\|z\|)^{l}\,\|z\|^{2t}\) (`ComplexCharacterData`), both in the
Langlands order `IsComplexLanglandsOrdered`: the real parts \(\operatorname{Re} t\)
weakly decrease along the list (Knapp 1994, (4.3)). Let `(ρ, π)` be an
irreducible admissible \((\mathfrak{gl}_n(\mathbb C), U(n))\)-module
(`IsComplexGKModule`, `IsIrreducibleGKModule`, `IsAdmissibleGKModule`) on a complex
vector space `V` in an arbitrary universe. Suppose that

* `W` is a subspace of the \(U(n)\)-finite functions of the standard module
  `complexStandardModule n ds` that is stable under the right translations
  `complexStandardRep n ds` and the right derivatives `complexStandardLie n ds`
  (`IsGKSubmodule`);
* `q : W → V` is surjective and respects the restricted compact and Lie actions
  (`IsGKSubquotientMap`), so `V` is a subquotient of the standard module of `ds`;
* `p` is a nonzero intertwining map (`IsComplexStandardIntertwining`) from the
  \(U(n)\)-finite functions of `complexStandardModule n es` to `V`, so `V` is a
  Langlands quotient of the standard module of `es`.

Write `a := es.map (fun d => d.exponent.re)` and
`b := ds.map (fun d => d.exponent.re)` for the lists of real parts. The conclusion
is the conjunction of

1. `a.sum = b.sum`;
2. `∀ k : ℕ, (a.take k).sum ≤ (b.take k).sum`;
3. `W ≠ ⊤ → ∃ k : ℕ, (a.take k).sum < (b.take k).sum`.

The first two parts hold for every such subquotient, including `W = ⊤`, where `V`
is a quotient of the whole standard module. The third part says that a subquotient
of a proper stable subspace has strictly dominated exponents. The statement places
no condition on the weights `l` or on the imaginary parts of the exponents, and it
allows coincident exponents in both lists.

## Mathematical origin

Since both lists are weakly decreasing, the three conditions say that the vector
`a` of real exponents of `V` lies below the vector `b` of the standard module in
the dominance order of \(\mathbb R^n\): `b - a` is a nonnegative combination of the
simple roots \(e_i - e_{i+1}\) of \(\mathfrak{gl}_n\), and in part 3 a nonzero one.
For the general linear group this is the order used in the comparison of
Langlands parameters:

* A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000), IV.4.10–4.13, printed
  p. 87: for Langlands data \(P, \sigma, \nu\), the Langlands parameter of every
  constituent of \(I_{P,\sigma,\nu}\) is at most \({}^0\operatorname{Re}\nu\), with
  equality exactly for the Langlands quotient \(J_{P,\sigma,\nu}\) (Proposition
  4.13);
* W. Casselman, *Canonical extensions of Harish-Chandra modules to representations
  of \(G\)*, Canad. J. Math. 41 (1989), Proposition 4.9, p. 406: an irreducible
  constituent of the maximal proper \((\mathfrak g, K)\)-stable subspace of an
  induced module has strictly smaller Langlands parameter.

Part 1 reflects that the center of \(GL_n(\mathbb C)\) acts on the standard module
of `ds` and on each of its subquotients by the product of the characters in `ds`,
and on a Langlands quotient of the standard module of `es` by the product of the
characters in `es`. Part 3 combines the equality case of Borel–Wallach IV.4.13 with
the fact that the Langlands quotient is the unique irreducible quotient of the
standard module (Knapp 1994, Theorem 4(a)), so that a proper stable subspace lies
in the maximal proper stable subspace.

The ordering, the characters and the standard modules follow A. W. Knapp,
*Local Langlands correspondence: the archimedean case*, Proc. Sympos. Pure Math. 55,
Part 2 (1994), (4.1)–(4.3) and Theorem 4, p. 405, as in
`ComplexGenericParameterReduction`.

## Related declarations

`RealLanglandsConstituentDominanceStatement` in `RealLanglandsConstituentDominance`
is the analogue for real standard modules. It assumes that the stable subspace is
proper and concludes the three comparisons together, while the complex statement
here also records the equality of totals and the weak comparisons for every stable
subspace.
