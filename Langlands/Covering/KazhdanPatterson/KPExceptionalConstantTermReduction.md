# Reduction of the exceptional constant-term holomorphy

`KPExceptionalConstantTermHolomorphyStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyStatement`)
asserts that, at an exceptional quasicharacter \(\omega\) of the cover of
\(GL_r(\mathbb A_K)\) of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §II.1, p. 114), the constant term along the Borel subgroup of
the continued Eisenstein series, multiplied by the normalizing factor
\(C(\nu) = \bigl(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\bigr)^{-1}\), is
holomorphic near \(0\), on a neighbourhood independent of the point \(g\).

This module splits that statement into two statements and proves that together
they imply it. It states the two statements and does not prove them.

* `KPContinuedConstantTermMeromorphyStatement`: the constant term of every
  continuation of the Eisenstein series is meromorphic on its common domain.
  This is analysis: it moves the continuation through the integral over
  \(N(K)\backslash N(\mathbb A)\). No exceptional hypothesis enters.
* `KPExceptionalFlatConstantTermHolomorphyStatement`: at an exceptional point,
  every meromorphic continuation of the constant term of the Eisenstein series
  of a flat family, multiplied by \(C\), agrees near \(0\) with a holomorphic
  function. This contains the computation of Kazhdan and Patterson.

[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)

## Setting

Both statements have a `Properties` form for the cover given by `D`, with the
lift `σ` of \(GL_r(K)\) and the character \(\varepsilon\) of the coefficients,
and a `Statement` form. The `Statement` form asserts the `Properties` form for
the number field cover built from the Hilbert symbol
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with its rational
splitting (`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`), and for every
injective character \(\varepsilon\) of \(\mu_n(K)\). Its binders are those of
`KPExceptionalConstantTermHolomorphyStatement`.

The notation is that of `KPExceptionalConstantTermHolomorphyProperties`:
\(\mathcal F_0(\omega)\) is `kpEisensteinSections`, \(E(\cdot, f)\) is
`kpEisensteinSeries D σ f`, the flat family through \(f\) is
`flatBorelFamily (kpNumberFieldAdelicProjection D) f`, written
\(\nu \mapsto f_\nu\), and the constant term is `borelConstantTerm` along the
unipotent lifts of `kpNumberFieldUnipotentLiftFamily`. The dominant range is
the set of \(\nu \in \mathbb C^r\) with \(\lambda + \operatorname{Re}\nu\)
dominant in the sense of `IsKPEisensteinDominant`, where \(\lambda\) is the
real exponent of \(\omega\) (`IsKPEisensteinExponent`).

## The first statement

`KPContinuedConstantTermMeromorphyProperties D c hOpen hπ hA σ hσ ε` asserts
the following. Let \(\omega\) be a quasicharacter of
`kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω` and real
exponent \(\lambda\). Let `Eis ν f` and an open set \(U \subseteq \mathbb C^r\)
satisfy the two defining properties of the continued Eisenstein series of
`KPExceptionalConstantTermHolomorphyProperties`:

* for \(\nu\) in the dominant range, every \(f \in \mathcal F_0(\omega)\) and
  every flat family \(F\) through \(f\) (`IsFlatBorelFamily`),
  `Eis ν f` \(= E(\cdot, F(\nu))\);
* for every \(f \in \mathcal F_0(\omega)\) and every point \(g\) of the cover,
  \(\nu \mapsto\) `Eis ν f g` is meromorphic on \(U\) (`IsMeromorphicOn`).

Then for every \(f \in \mathcal F_0(\omega)\) and every \(g\), the function
\(\nu \mapsto\) `borelConstantTerm (Eis ν f) g` is meromorphic on the same set
\(U\): it is holomorphic on \(U\), and every point of \(\mathbb C^r\) has a
connected open neighbourhood \(N\) with holomorphic functions \(d\) and \(h\)
on \(N\), \(d \not\equiv 0\), such that \(d\) times the function equals \(h\)
on \(U \cap N\).

**Why it is expected to hold.** The statement is derived from step 1 of the
argument on the page of `KPExceptionalConstantTermHolomorphyStatement`, which
follows Kazhdan and Patterson (p. 109; Theorem II.1.3, p. 111). They continue
\(E\) as a meromorphic function with values in functions on the cover: near
every point, \(E(\nu, f_\nu) = d(\nu)^{-1}\Phi(\nu)\) with \(d \not\equiv 0\)
scalar holomorphic and \(\Phi\) holomorphic with values in the continuous
functions with the topology of uniform convergence on compact sets. The
constant term averages over a compact quotient, so it is continuous and linear
for that topology, and \(d(\nu)\) times the constant term of `Eis ν f` at
\(g\) is the holomorphic function \(\nu \mapsto\) (constant term of
\(\Phi(\nu)\))\((g)\). Holomorphy on all of \(U\), including the points of
\(U\) where \(d\) vanishes, comes from Cauchy's formula in one variable on a
circle where \(d\) has no zero. This bounds `Eis ν f` uniformly on compact
sets for \(\nu\) near each point of \(U\), so the average over the compact
quotient is holomorphic there.

## The second statement

`KPExceptionalFlatConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε`
asserts the following. Let \(\omega\) be as above and exceptional
(`IsKPAdelicExceptionalCharacter`), with root characters \(\chi_{ij}\)
(`IsKPRootPowerHeckeCharacter`) and their completed L-functions
\(\Lambda_{ij}\) (`HeckeCharacter.IsCompletedLFunction`), \(i < j\). Let \(C\)
be holomorphic at \(0\) with
\[
  C(\nu) = \Bigl(\prod_{i<j}\Lambda_{ij}\bigl(n(\nu_i-\nu_j)\bigr)\Bigr)^{-1}
\]
for all \(\nu\) near \(0\) at which every \(\Lambda_{ij}\) is holomorphic at
\(n(\nu_i-\nu_j)\); this is the same hypothesis as in
`KPExceptionalConstantTermHolomorphyProperties`. Then for every
\(f \in \mathcal F_0(\omega)\) there is a neighbourhood \(W\) of \(0\) such
that for every \(g\) there is a function \(H\), holomorphic on \(W\), with the
following property. If \(\psi\) is meromorphic on an open dense set \(V\) and
\[
  \psi(\nu) = \bigl(\text{constant term of } E(\cdot, f_\nu)\bigr)(g)
\]
for every \(\nu \in V\) in the dominant range, then
\(C(\nu)\,\psi(\nu) = H(\nu)\) for every \(\nu \in W \cap V\).

The neighbourhood \(W\) depends on \(f\) but neither on \(g\) nor on
\(\psi\). The statement does not assert that a meromorphic \(\psi\) exists;
that is a consequence of the continuation of \(E\), the content of the first
statement. Any two such \(\psi\) agree where both are holomorphic, by the
identity theorem
(`Langlands.Analysis.Meromorphic.IsMeromorphicOn.eqOn_of_eqOn_open`), because
the dominant range is a nonempty open set.

**Why it is expected to hold.** The statement is derived from steps 2 to 7 of
the argument on the page of `KPExceptionalConstantTermHolomorphyStatement`,
which follow Kazhdan and Patterson, pp. 109–114. In the dominant range the
constant term is \(\sum_w (I_w f_\nu)(g)\) (Proposition II.1.2, p. 110).
Outside a finite set \(S\) of places, the unramified computation writes each
term through ratios of partial L-functions of the root characters; at \(S\)
it is a joint local integral that is holomorphic on a polydisc \(P\) about
\(0\) whose size depends only on \(n\). Each term is meromorphic on the open
positive chamber, a connected tube that contains the dominant range and, at an
exceptional point, the polydisc \(P\). So every meromorphic \(\psi\) as above
agrees with \(\sum_w (I_w f_\nu)(g)\) there, wherever both are holomorphic.
After multiplication by \(C\), each term is a nonzero constant times
reciprocal completed L-functions \(\Lambda_{ij}(n(\nu_i-\nu_j))^{-1}\) and
reciprocal partial L-functions \(L^S(\chi_{ij}, 1+n(\nu_i-\nu_j))^{-1}\),
which are holomorphic near \(0\), times entire local factors and the joint
integral at \(S\). One neighbourhood \(W \subseteq P\) of \(0\) on which the
scalar factors are holomorphic serves for every \(g\), and \(H\) is the sum of
the normalized terms.

## The reduction

`kpExceptionalConstantTermHolomorphyProperties_of_flat` proves
`KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε` from the
two `Properties` statements for the same data. Given \(\omega\), `Eis`, \(U\),
\(C\) and \(f\), the second statement gives the neighbourhood \(W\), and for
every \(g\) a holomorphic \(H\). It is applied to
\(\psi(\nu) =\) `borelConstantTerm (Eis ν f) g` and \(V = U\):

* \(\psi\) is meromorphic on \(U\), by the first statement;
* for \(\nu \in U\) in the dominant range, the first defining property of
  `Eis`, applied to the flat family `flatBorelFamily` through \(f\)
  (`isFlatBorelFamily_flatBorelFamily`), gives
  `Eis ν f` \(= E(\cdot, f_\nu)\), so \(\psi(\nu)\) is the constant term of
  \(E(\cdot, f_\nu)\) at \(g\).

So \(C(\nu)\,\psi(\nu) = H(\nu)\) on \(W \cap U\), which is the conclusion of
the target.

`kpExceptionalConstantTermHolomorphyStatement_of_flat` proves
`KPExceptionalConstantTermHolomorphyStatement` from
`KPContinuedConstantTermMeromorphyStatement` and
`KPExceptionalFlatConstantTermHolomorphyStatement`, at the same universe, by
applying the `Properties` reduction to the Hilbert-symbol cover.
