# Transport of rational cosets and normalized constant terms

`Langlands.Endoscopy.Truncation.pairTransport` proves
[`PairTransportStatement`](PairTransport.md). Let $b$ be the action of the
$F$-automorphism $e$ on $A=G(\mathbb A_F)$, and let $\Gamma$ be the image of
$G(F)$ in $A$. Suppose that $e$ pulls the parabolic and radical at $J'$ back to
those at $J$ as subgroup functors.

## Rational cosets

Naturality of the principal map (`map_rational`) applied to $e$ and its inverse
shows that $b$ restricts to a bijection of $\Gamma$. For a morphism $p:H\to G$,
`principal_mem_image` uses `rational_injective` to identify membership of a
principal point in `rationalImage F p` with membership of its rational preimage
in the range of $p$ evaluated over $F$. Thus the parabolic matching equality
applies to every $yx^{-1}$ for $x,y\in\Gamma$. It gives

$$
yx^{-1}\in P_J(F) \quad\Longleftrightarrow\quad
b(y)b(x)^{-1}\in P_{J'}(F),
$$

where the parabolic groups denote their principal images. This is the relation
`QuotientGroup.rightRel` on each side. `matched_cosets` applies `Quotient.congr`
to obtain the equivalence taking $[\delta]$ to $[b(\delta)]$.

## Radical integrals

Put $W=N_J$, $V=N_{J'}$ and $y=b(xa)$ for arbitrary $x,a\in A$. First restrict
left $\Gamma$-invariance of $\varphi$ to $P_{J'}(F)$. Measurability and boundedness
on compact sets then give convergence of the target constant term at $y$ by
`ArthurTruncation.hasConstantTerm_of_locallyBoundedInvariant`.

Since $W=e^{-1}V$, `AdelicSubgroupPoints.rationalQuotientIso` sends the class of
$n\in W(\mathbb A_F)$ to the class of $b(n)$ in $V(F)\backslash V(\mathbb A_F)$.
Take $n$ to be the chosen representative of a source class. On the target,
`evalOnQuotient_mk` allows evaluation at $b(n)$ even if the chosen representative
there differs. Indeed, the rational subgroup of $V$ maps into $\Gamma$, so
$n'\mapsto\varphi(n'y)$ descends by `RankinSelbergGlobal.Unfolding.out_eq_lift`.
The character is trivial on $V(\mathbb A_F)$, giving the pointwise identity

$$
(\operatorname{weighted}\ b\ \omega\ a\ \varphi)(nx)
=\omega(b(n)y)\varphi(b(n)y)=\omega(y)\varphi(b(n)y).
$$

The target quotient is compact by `StandardConstantTerm.compactSpace_standardUnipotent`.
For the normalized quotient Haar measures, `matched_integrals` uses
`integrable_comp_rationalQuotientIso_iff` to pull back convergence and
`integral_comp_rationalQuotientIso` to pull back the integral. Factoring out the
constant $\omega(y)$ gives the asserted identity with no change of mass. This
argument only needs the character's triviality on the target radical among the
additional character hypotheses in the statement.
