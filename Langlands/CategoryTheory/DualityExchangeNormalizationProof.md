# Normalizing the two Jacquet comparisons

`Langlands.CategoryTheory.DualityExchange.normalization` proves
[`NormalizationStatement`](DualityExchangeNormalization.md). Fix the four
adjunctions $s\dashv i\dashv r$ and $s'\dashv i'\dashv r'$, denoted by
$b,a$ and $b',a'$ respectively. Let $D,d$ be the contravariant equivalences
and fix $\phi:i\circ d\simeq D\circ (i')^{\mathrm{op}}$. We compose from
right to left.

## Which maps are forced?

Write $m_{u,v}$ for `mateEquiv u v` and $R,S$ for `firstToSecond` and
`secondToFirst` at $\phi$. By the [definition of the isomorphism
correspondence](InductionMates.md),
$$
 R^{-1}=m_{(b')^{\mathrm{op}},a}(\phi),\qquad
 S=m_{(a')^{\mathrm{op}},b}^{-1}(\phi^{-1}).
$$
The opposite adjunction interchanges the source unit and counit. For the
first exchange, `AdjunctionLift.mate_iff_unit` and
`AdjunctionLift.mate_iff_counit` each identify the corresponding test on
$\rho$ with $m_{(b')^{\mathrm{op}},a}(\phi)=\rho^{-1}$. Equality of the
inverses gives $\rho=R$. For the second exchange each test on $\sigma$
is equivalent to $m_{(a')^{\mathrm{op}},b}(\sigma)=\phi^{-1}$. Applying
the inverse bijection gives $\sigma=S$. These equivalences also prove the
four identities for $R,S$ by reflexivity.

Thus postcomposition by automorphisms $u,v$ gives `Exchanges` precisely
when $u\circ\rho=R$ and $v\circ\sigma=S$. The cancellation lemma
`correct_iff` gives the unique solution
$$
 u=R\circ\rho^{-1},\qquad v=S\circ\sigma^{-1}.
$$

## Transport under a change of equivalences

For two general adjunctions $i\dashv r$ and $i'\dashv r'$, the lemma
`squares_iff` compares the two squares in `AdjunctionLift.IsLift`.
Suppose $\phi:iF_b\simeq Fi'$ and $\theta:iE_b\simeq Ei'$ have mates
$\psi^{-1}$ and $\chi^{-1}$. For $\alpha:F_b\simeq E_b$ and
$\beta:F\simeq E$, the square on left adjoints is
$$
 (\beta i')\circ\phi=\theta\circ(i\alpha).
$$
Taking mates is injective. The identities `mateEquiv_comp_whiskerLeft`
and `mateEquiv_whiskerRight_comp` from
`WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate` therefore
make this equation equivalent to
$$
 (r\beta)\circ\psi^{-1}=\chi^{-1}\circ(\alpha r').
$$
Moving the inverse isomorphisms across the equality gives the square
$\chi\circ(r\beta)=(\alpha r')\circ\psi$ on right adjoints.

For $(b')^{\mathrm{op}},a$ the given induction square is the left square,
so the forward implication yields the square for $R$. For
$(a')^{\mathrm{op}},b$ induction occurs on the right. Interchanging
$\alpha,\beta$ and reading the given equality in reverse supplies the
right square, so the backward implication yields the square for $S$.
Together these give both `IsLift` conclusions for the prescribed change of
dualities.
