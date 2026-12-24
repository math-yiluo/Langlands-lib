# Invariant descent with the individual rational terms determined

`SystemDescentStatement` states a conditional form of Arthur, *A stable
trace formula II. Global descent formulas*, §1, pp. 12–13, (1.4)–(1.5),
and adds uniqueness for the inner scalars. The simultaneous elliptic
coefficients are from *A stable trace formula I. General expansions*,
§7, (7.1)–(7.4). The statement uses the following inputs.

* Assume `RationalComponentRatioStatement`, `InducedClassNumberStatement`,
  `UnipotentBoundedStatement`, `UnipotentOutsideStatement`,
  `RationalUnipotentRatioStatement`, `UnipotentCentralProjectionStatement`
  and `UnipotentClassStatement`.
* Fix a number field, global reductive $K$-groups and a global central
  extension with quotient $Q$. Take $S$ sufficiently large in the filter
  of finite sets ordered by inclusion, containing the archimedean places.
  Require hyperspecial levels outside $S$, containment of the integral levels
  almost everywhere and triviality of the kernel character on bounded
  subgroups outside $S$.
* Fix an ambient coefficient case in the range of a simultaneous solution,
  an admissible ordinary elliptic label $e$, and a raw function with the
  `RawInvariant.Projection` hypotheses at $e$ (I, §2, pp. 27–30, (2.4), (2.6)).
  At every bounded representative in the rational semisimple fibre assume
  the existence of a `SystemSlice` from the same solution admitting
  `MeasuredSlice` data for that raw function. These include local Jordan
  transport and basis data, the levels (1.5) and their hyperspeciality,
  unipotent representatives and ratios, the descendant projection and
  the measure, conjugation and raw comparison hypotheses. These inputs
  concern individual representatives.

For a rational class $d$ in this fibre let $w(d)$ be its ellipticity and
level indicator in $Q$ at the image levels. Define $a(d)$ to be zero
when $w(d)=0$. Otherwise take the inner sum at any such measured slice
above $d$. `InvariantTerm.value` computes this sum over distinct labels in
the local component orbit of the inverse Jordan coordinate. Each label
contributes its descendant $a_{\rm ell}$, and the sum is divided by the
order of the group of rational points of the full centralizer modulo the
rational points of its neutral component in $Q$.

The assertion is that there exists exactly one such function $a$. For
every choice of outer rational representatives, the weighted terms have
finite support and
$$
a^G_{\rm ell}(e) = \sum_d w(d) a(d).
$$
Thus an empty rational fibre gives zero. The uniqueness assertion concerns
the scalars with this zero extension for fixed ambient data. It is motivated
by varying one summand in (1.4) at a time. This file states the result and
does not prove it.
