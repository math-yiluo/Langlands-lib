# Constructing the operator model from a full comparison

`TerminalOperatorModel` provides the comparison for the operator model used in the
application of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix B.3. This is a categorical consequence
of a full comparison. It does not assert the analytic proportionality of operators.

Let $j:H\to G$ describe restriction, $D$ be the connected functor on the given full
subcategory, and $F$ the full functor. Write $X=F(\sigma)$. The data include
$u:X|_H\simeq D(\sigma|_H)$ and $e:X\simeq\chi\otimes\rho$ with $\chi$ trivial
along $j$. Then `comparison` uses the single isomorphism $eu^{-1}$ on restriction.
In the application $F$ can be the signed terminal functor, $u$ its restriction
identification followed by the identification of the connected terminal model with
$D$, and $e$ a lifted opposite induction comparison. The trivial character suffices
when that comparison already has the prescribed target.

For two such data with the same $j,D,F,\chi$, `transport` sends a full morphism $f$
to $e'F(f)e^{-1}$, removing the common twist on both sides. `Natural` is precisely
$u'F(f)=D(f|_H)u$. Under this hypothesis, `restrict_transport` proves that the
restriction of the resulting full intertwiner equals `dualMap` through the two
connected comparisons. The proof evaluates both maps and cancels $u'$ with its
inverse. It applies even when $f$ mixes the two supports.

For an invertible endomorphism $R$ of $\sigma$, `automorphism` uses the image under
$F$ of the smooth isomorphism associated to $R$. Given naturality on all full
endomorphisms and the connected functor and induction instances required by
`AubertModel`, `model` uses this automorphism for $B$ and `comparison` for $\iota$.
The transport equation follows from `restrict_transport` at $R$. If the connected
subcategory is stable under retracts, `fullEndomorphisms` follows by the same formula
at each endomorphism, with the same $\iota$ throughout.
