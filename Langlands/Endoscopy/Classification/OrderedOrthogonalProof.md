# Comparing the full parabolic trace with the component operators

`orderedOrthogonal` proves [OrderedOrthogonalStatement](OrderedOrthogonal.md).
Fix a key for the full even orthogonal group $G$ and a component
representative $s$. Assume the geometric operators and `OrthogonalCuts`.
For every irreducible label $\pi$ and test $f$ supported on the component
selected by $s$, the corresponding model distribution has value

$$
  \sum_p (-1)^{\mathrm{rank}(p)}
    \Theta_{i_p r_p(\pi|_H)}(f|_H).
$$

Here $H$ is the acting subgroup, $i_p$ and $r_p$ are normalized induction
and Jacquet functors for the cut $p$, and the measure on $H$ is the
restriction of the table measure. This is [Models.Induction](LeviExpansion.md).
For $s$ in the plus subgroup we use the inner model. Otherwise we use
the outer model, with the sign for invariant parabolics in B. Xu,
*On Mœglin’s parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, p. 946, as implemented in
[ExtensionSystem.outer](LocalIndexTwoAubert.md).

## Restricting one stable term

In positive degree write $K$ for the identity subgroup, $\epsilon$ for the outside
involution and $P=MU$ for a full parabolic with $\epsilon\in M$ and
$U\subseteq K$. The map `restrictJacquet` identifies the restriction of
the normalized Jacquet module to $M\cap K$ with the normalized Jacquet
module of the restriction to $K$. On coinvariants it sends the class
of $v$ to the class of $v$. The comparison of the two Haar modulus
characters under the subgroup inclusion shows that it respects the
normalized actions.

The positive character used for the half modulus takes the value one
on an involution. Thus the inverse half modulus also contributes one
and the Jacquet action of $\epsilon$ sends $[v]$ to $[\pi(\epsilon)v]$.
Since $K$ has index two and $\epsilon\in P$, we have $PK=G$.
The isomorphism [IndexTwo.Parabolic.stableIso](../../Representation/Aubert/Twisted/StableInduction.md)
restricts induced sections to $K$. Composing it with induction of
`restrictJacquet` gives `termEquiv`. At a point $k$ of $K$, if a
section takes the value $[v]$ at $\epsilon k\epsilon$, its outside
translate restricts to the value $[\pi(\epsilon)v]$ at $k$.

`termOnChart` uses surjectivity of the coinvariant quotient and this
evaluation identity at every $k$. The inverse chart automorphism
is conjugation by $\epsilon$ since that automorphism is involutive.
Consequently the outside operator corresponds exactly to the natural
term transport of the extension chart.

## Characters and signs

`compareCoset` transports admissibility from the connected term through
the equivalence and then from the open subgroup to the full group.
Conjugating the outside operator by the equivalence preserves the
twisted character. On a test vanishing on $K$, `character_of_vanish_on`
identifies the twisted character on $k\mapsto f(\epsilon k)$ with the full
character on $f$. The measure on $K$ is the pullback of the table measure
by inclusion. Since `OuterCuts` requires $H$ to contain every element
of $G$, its inclusion is a measure-preserving equivalence by `fullMeasure`.
The subgroup conditions on the cut let `fullTrace` transport the full
induced Jacquet representation along this equivalence. Combining the two
character comparisons gives `stableTrace`.

For the outside sum the cut indices correspond to invariant subsets $I$
of removed roots. Its sign is $(-1)^{z_\epsilon+\#(I/\langle a\rangle)}$,
where $z_\epsilon$ is the fixed split center rank and $a$ is the root
involution. For the inner sum $H=K$, and `innerTrace` identifies the two
terms by the subgroup equalities and the definition of restriction.
Here all subsets occur, with sign $(-1)^{z+|I|}$ for split center rank $z$.
In both cases `Fintype.sum_equiv` reindexes the sum and `pow_add`
separates the common sign from the one depending on $I$.

## Degree zero

Validity of the orthogonal index forces `Index.splitEven 0`, and the
endpoint hypothesis makes the group trivial. On the inside, the unique rank-zero
cut contributes the original character by `endpointInductionJacquetIso`
and preservation of the measure. On the outside every supported test
vanishes everywhere, so both linear forms give zero for any family of cuts.
