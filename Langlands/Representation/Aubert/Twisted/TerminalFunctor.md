# The full signed terminal functor and exchanged supports

This construction combines the terminal functor in `General.Naturality` with the
index-two extension in `Twisted.Extension`. Its motivation is the signed action in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix B, §§B.4–B.5, and the two supports in Proposition B.3.2(2b).

Let $H$ be an open subgroup of $G$ with the data `D : IndexTwo H` and outside
involution $\epsilon$. `TerminalData` records a family of decompositions in removed-root
order on $H$. The action of $\epsilon$ on $H$ preserves the family up to an involutive
permutation of the roots. For each degree $k$, `fullFunctor` on smooth complex
representations of $G$ restricts to the ordinary terminal quotient in degree $k$ of
the restriction to $H$. The natural isomorphism `restriction` is the identity on vectors.
The operator on this quotient is induced by the signed permutation of the degree
summands applied to the action of $\epsilon$ on the input. In particular the operator
uses the orientation in `Twisted.ComplexAction`. The full functor acts by the usual
terminal maps. Functoriality, additivity and complex linearity follow on underlying
vectors from the corresponding identities for the connected functor.

For maps $f,f'$ on the restrictions satisfying $f' E_A=E_B f$, where $E$ denotes
$\epsilon$ on the input, `map_component` gives the same equation after applying the
ordinary terminal functor $T$ and replacing $E$ by the signed quotient action $E_T$.
This is `terminalMap_terminalTwist` on the two restrictions. Apply it to the projection
$p$ of `ExchangedSupports` and $1-p$. Functoriality and additivity give
$$T(p)^2=T(p),\qquad (1-T(p))E_T=E_T T(p).$$
Since $E_T^2=1$, this gives the complementary projection by conjugation.
Thus `mapSupport` produces an exchanged pair on the full quotient with no condition
on the orientation sign. This calculation is internal to the terminal model. It holds
for arbitrary $k$ and does not identify the degree of Aubert duality on a given support
or compare the quotient with parabolic induction.
