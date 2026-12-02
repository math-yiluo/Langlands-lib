# Splitting of the quadratic scalar graph cover over PGL₂(𝒪)

`Langlands.Covering.BrylinskiDeligne.pgl2IntegralSplitting` proves
`Langlands.Covering.BrylinskiDeligne.PGL2IntegralSplittingStatement.{u}`.
For a nonarchimedean local field \(F\) of odd residue characteristic, a
witness \(h_\zeta\) of a primitive square root of unity in \(F\), and
\(\eta\in F^\times\), let \(c_\eta(z)=(\eta,z)_2\). The theorem shows that
the map \(\mathrm{PGL}_2(\mathcal O_F)\to\mathrm{PGL}_2(F)\) lifts to a
group homomorphism into `PGL2ScalarGraph.Extension c_η` exactly when the
normalized order of \(\eta\) is even.

## The Hilbert symbol on integral units

For \(b\in\mathcal O_F^\times\), the lemma `hilbertNormResidue_integerUnit`
computes

\[
(\eta,b)_2 =
\operatorname{tameResiduePower}(\bar b)^{\operatorname{ord}(\eta)},
\]

where \(\bar b\) is `unitsToResidue F b` and \(\operatorname{ord}\) is
`normalizedUnitOrder F`. The proof applies `hilbertNormResidue_tame`
to express \((\eta,b)_2\) by the inverse of the tame symbol of
\((\eta,b)\) for `discreteLocalValuation F`. By `tameSymbol_swap`,
that inverse is the tame symbol of \((b,\eta)\).
Since \(b\) lies in the valuation ring's unit group,
`tameSymbol_unitGroup_left` makes this the reduction of \(b\) to the
power \(\operatorname{ord}(\eta)\). The residue-field identification
`discreteResidueEquiv F` carries this reduction to `unitsToResidue F b`,
and `tameResiduePower` commutes with integer powers.

`exists_tameResiduePower_ne_one` lifts a generator \(g\) of the cyclic
residue unit group to an integral unit \(b\). By
`rootsOfUnityReduction_tameResiduePower`, the reduction of
\(\operatorname{tameResiduePower}(g)\) is \(g^{N/2}\), where
\(N=|k_F^\times|\) for the residue field \(k_F\). The divisibility
`rootDegree_dvd_residueCard_sub_one` gives \(2\mid N\). Since
\(0<N/2<\operatorname{orderOf}(g)=N\), this power and hence
\(\operatorname{tameResiduePower}(\bar b)\) are nontrivial.

## Even order

Each \(a\in\mu_2(F)\) satisfies \(a^2=1\), so an even integer power
of \(a\) is \(1\). If \(\operatorname{ord}(\eta)\) is even, the
unit calculation therefore gives \(c_\eta(z)=1\) for every
\(z\in\mathcal O_F^\times\). The homomorphism
\(\mathrm{GL}_2(\mathcal O_F)\to\overline G_\eta\),
\(k\mapsto[(k,1)]\), uses the ring inclusion into \(F\) on the first
coordinate. On the centre, `PGL2ScalarGraph.mk_scalar_one` gives
\([(zI,1)]=\iota(c_\eta(z)^{-1})=1\), where \(\iota\) is
`PGL2ScalarGraph.inclusion c_η`. The map descends to
\(\mathrm{PGL}_2(\mathcal O_F)\) by `QuotientGroup.lift`. On each
matrix representative, the projection agrees by definition with
`Matrix.ProjGenLinGroup.map (algebraMap 𝒪[F] F)`.

## Odd order

An odd integer power of \(a\in\mu_2(F)\) is \(a\) itself. Choose
\(b\) with \(\operatorname{tameResiduePower}(\bar b)\ne 1\) as above,
so \(c_\eta(b)\ne 1\) when \(\operatorname{ord}(\eta)\) is odd.
Let \(x\) be the class in \(\mathrm{PGL}_2(\mathcal O_F)\) of the
matrix \(w(b)\) with rows \((0,b)\) and \((1,0)\).
`PGL2ScalarGraph.swapMatrix_sq` gives \(w(b)^2=bI\), hence \(x^2=1\).

If \(s\) is a lift, \(s(x)\) and
\(y=[(w(b),1)]\) over \(F\) have the same projection. By
`PGL2ScalarGraph.ker_projection` they satisfy
\(s(x)=y\,\iota(a)\) for some \(a\in\mu_2(F)\).
The inclusion is central, and `PGL2ScalarGraph.swapLift_sq` gives

\[
1=s(x)^2=y^2\,\iota(a^2)=\iota(c_\eta(b)^{-1}).
\]

Injectivity of \(\iota\) forces \(c_\eta(b)=1\), a contradiction.

## Source

Gan and Gao state the criterion on printed p. 191 of *The Langlands–Weissman
program for Brylinski–Deligne extensions*, Astérisque 398 (2018). Their
condition is that the square class of \(\eta\) have an integral-unit
representative. For a uniformizer \(\varpi\), an element \(\eta\) of order
\(2m\) has integral-unit representative \(\eta/\varpi^{2m}\), and an
integral unit times a square has even order. The tame assumption appears on printed
p. 207. The sufficient condition follows Theorem 4.2 on printed p. 211,
and §4.6 on printed pp. 211–212 gives the scalar graph quotient and
the uniformizer obstruction via a character of \(\mathrm{GL}_2(\mathcal O_F)\).
The Lean proof uses the involution above for every odd order, and uses
the tame formula over all the local fields in the statement.
[Gan and Gao, Astérisque 398](https://smf.emath.fr/publications/le-programme-de-langlands-weissman-pour-les-extensions-de-brylinski-deligne)

Literature ID `gan-gao-2018-langlands-weissman-program`.
The corresponding one-based pages are 209, 225, and 229–230 in the retained
PDF, whose SHA-256 is
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
