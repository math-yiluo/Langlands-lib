# Root filtrations under scalar extension with scaled order

Let \(K/k\) be a field extension and \(G\) a smooth connected reductive
group over \(k\) with a maximal split torus \(i\colon S\to G\) and a
centralizer datum \(C\): the centralizer \(Z\) of \(S\), its inclusion
\(C.j\colon Z\to G\) and the morphism \(C.s\colon S\to Z\) with
\(C.j\circ C.s=i\). Rational characters of \(Z\) restrict to \(S\) by
pullback along \(C.s\). Write \(G_K\), \(S_K\) and \(i_K\) for the base
changes along \(k\to K\). The module compares root filtrations of
apartment classes for \((G,S)\) over \(k\) and for \((G_K,S_K)\) over
\(K\) when the order of \(K\) restricts to a positive multiple \(c\) of
the order of \(k\). For a finite extension of ramification index \(e\)
with normalized orders, \(c=e\).

## Main statement

`IntegerValuation.RamifiedRootFiltrationComparisonStatement` (universe
parameter `u`, proved by `IntegerValuation.ramifiedRootFiltrationComparison`)
assumes:

- discrete valuations \(v\) on \(k\) and \(w\) on \(K\) and a real
  \(c>0\) with \(\operatorname{ord}_w(t)=c\cdot\operatorname{ord}_v(t)\)
  for every \(t\in k^\times\), and \(\operatorname{ord}_v\) not
  identically zero;
- an apartment class \(D\) (`KPApartmentData`) for \(i\) with order
  \(\operatorname{ord}_v\), centralizer compatible with \(v\) for \(C\)
  (`IsOmegaCompatible v D C`);
- an apartment class \(E\) for \(i_K\) with order \(\operatorname{ord}_w\);
  the evaluation of characters restricted along the base-changed
  \(C.s\) is bijective (`hK`), and every member of \(E\) is centralizer
  compatible with \(w\) for the base-changed centralizer datum.

Here the literal restriction `RootFunctionFamily.fieldRestrict` of a
root-function family \(\psi\) for \((G_K,S_K)\) is the family for
\((G,S)\) whose value at a character \(a\) of \(S\) and \(g\in G(k)\)
is \(\psi(a_K,g_K)\): it evaluates \(\psi\) at the base change \(a_K\)
of \(a\) and at the scalar extension \(g_K\) of \(g\) (`rationalExtend`).

The statement concludes that there are a map \(e\) from the apartment of
\(D\) to the apartment of \(E\) and a map
\(f\colon\) `D.ReducedBuilding` \(\to\) `E.ReducedBuilding` with:

1. `RootFunctionFamily.fieldRestrict (e x).val = x.val.rescale c`: the
   literal restriction of the root-function family of \(e(x)\) is the
   family of \(x\) with all values multiplied by \(c\);
2. for every nonzero character \(a\) of \(S\), every real \(r\) and every
   \(g\in G(k)\), \(g\) lies in \(D\)`.filtration x a r` if and only if
   \(g_K\) lies in \(E\)`.filtration (e x) a_K (c·r)`;
3. \(f\) maps the image of \(x\) in the reduced building of \(D\) to the
   image of \(e(x)\) in the reduced building of \(E\);
4. \(f(g\cdot z)=g_K\cdot f(z)\) for \(g\in G(k)\);
5. literal restriction is injective on the apartment of \(E\).

The codomain of \(f\) is `E.ReducedBuilding`, the quotient (by sharp
fixers) attached to the supplied class \(E\) for \(i_K\). It is the
Bruhat–Tits reduced building of \(G_K\) when \(E\) is the apartment class
of the maximal split torus \(S_K\); the statement does not assume that
\(S_K\) is maximal split in \(G_K\).

The theorem `IntegerValuation.exists_mulDepth_apartment_comparison` is
the same result with the hypotheses as arguments.

## Proof

Let \(v'\) be the restriction of \(w\) to \(k\). Its order is
\(c\cdot\operatorname{ord}_v\), so \(v'\) is nontrivial. Relative roots of
a maximal split torus of a connected reductive group have opposite
rank-one factor pairs (`rootRankOneFactorization`). Hence
`fieldRestrictApartment` restricts \(E\) literally to an apartment class
\(A\) for \(i\) with order \(\operatorname{ord}_{v'}\), and
`fieldRestrictApartment_isOmegaCompatible` shows that \(A\) is
centralizer compatible with \(v'\).

The rescaled class `(D.rescale c hc).reindexOrder` has the same order
\(\operatorname{ord}_{v'}=c\cdot\operatorname{ord}_v\). It is also
centralizer compatible with \(v'\) (private lemma
`omegaCompatible_rescale`). The centralizer translation of a point of
\(Z(k)\) is determined by its pairings with the restrictions to \(S\) of
the rational characters of \(Z\) (bijectivity of `C.bijective`), and
those pairings are minus the orders of the character values
(`eval_centralizerTranslation`). Hence the
translation for \(v'\) is \(c\) times the one for \(v\) (private lemma
`centralizerTranslation_rescale`). The compatibility identity for \(D\)
then rescales term by term.

Both classes are centralizer compatible with \(v'\) for the same maximal
split torus and centralizer datum, so they are equal
(`IsOmegaCompatible.eq_of_isMaximalSplitTorus`). Every rescaled point
`D.rescaleAffineEquiv hc x` is therefore a point of \(A\). Extending it
back along `KPApartmentData.fieldExtendPoint` gives \(e(x)\), and
`fieldRestrictPoint_fieldExtendPoint` gives conclusion 1. Conclusion 2
follows from the literal preimage formula `rootFiltration_fieldRestrict`
and `filtration_rescalePoint`, which says that the filtration of \(D\) at
\(x\) and depth \(r\) is the filtration of the rescaled class at the
rescaled point and depth \(c\cdot r\).

The map \(e\) is equivariant for the normalizer \(N(k)\) of \(S\) acting
through \(N(k)\to N(K)\). This uses `rescaleAffineEquiv_smul` and
`fieldExtendPoint_normalizer`. The sharp fixer of \(x\) is generated by
the root fixers at depth \(0\), and their images lie in the reduced fixer
of \(e(x)\) by conclusion 2. So `ApartmentQuotient.lift` gives \(f\), with
conclusions 3 and 4. Conclusion 5 is `fieldRestrictPoint_injective`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023): root-group
filtrations from an affine root system and apartment points, Definition
6.1.2, printed p. 199 (PDF p. 230); uniqueness of the apartment for a
fixed maximal split torus, Proposition 6.2.6, printed p. 216 (PDF p. 247).
For a tame Galois extension, §12.9.1, printed pp. 463–464 (PDF pp.
494–495), extends one valuation from \(k\) to the upper field, and
Theorem 12.9.2, printed p. 464 (PDF p. 495), identifies the building over
\(k\) with the Galois-fixed part of the upper building as metric spaces;
that is the common-valuation comparison this module refines. The change
of depth comes from normalizing the two orders separately: for a finite
extension of ramification index \(e\), the normalized order of the upper
field restricted to \(k\) is \(e\) times the normalized order of \(k\)
(Serre, *Local Fields*, Ch. I §4, p. 15, before Proposition 11), so
\(c=e\). The scaled filtration formula (depth \(r\) below, \(c\cdot r\)
above) and the statement for arbitrary \(c>0\) and arbitrary field
extensions are derived here. Registered texts:
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`;
`serre-1979-local-fields`, SHA-256
`109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
