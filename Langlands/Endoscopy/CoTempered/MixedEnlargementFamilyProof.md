# Proof for a GL pair outside the mixed string in a fixed family

`Langlands.Endoscopy.CoTempered.mixedEnlargementFamily` proves
[`MixedEnlargementFamilyStatement`](MixedEnlargementFamily.md). The statement
takes [`MixedReplacementStatement`](MixedReplacement.md) and
[`MixedCharacterFamilyStatement`](MixedCharacterFamily.md) as hypotheses, and
the proof applies them as given. The argument is entirely in block
coordinates. It is the argument of `mixedEnlargement` in
[`MixedEnlargementProof`](MixedEnlargementProof.md), with the even data
`StarChain.EvenFamilyData` of a specified family of tails in place of
`StarChain.EvenData`. The three auxiliary lemmas below are private, so this
module states and proves its own copies.

Write $[j]=(\rho,j)$ for the blocks on the line of the string, $d$, $t$ and
$m$ for its first length, last length and multiplicity at $d$, $(b,n)$ for
the GL pair and $\phi'=\phi+2(b,n)$ for the enlarged parameter of $\xi$.
The hypothesis is $b\ne\rho$ or $n<d$. Put $q=$ `S.cotValue ξ`, the
co-tempered generator values of $\xi$.

## Co-tempered values on the old blocks

The lemma `unchanged` shows that `correction` $\phi'$ and `correction` $\phi$
agree at every $(c,e)$. The correction depends only on the parity of $e$ and,
for odd $e$, on the parity of the number of blocks over $c$. Adding two copies
of $(b,n)$ raises that number by two over $b$ (`baseCount_add_pair`) and leaves
it unchanged over every other class. Since `S.param σ` is $\phi$,
`S.param ξ` is $\phi'$ and the generator values of $\xi$ and $\sigma$ agree on
the blocks of $\phi$, it follows that $q=p$ on every block of $\phi$.

## The same case (4c) on the enlarged parameter

The lemma `enlarge` builds a `StarChain` $B$ on $\phi'$ for $q$ with the same
$\rho$, $d$ and $t$. For every $e\ge d$ the pair $(b,n)$ differs from $[e]$:
either $b\ne\rho$, or $n<d\le e$. Hence $\phi'$ and $\phi$ have the same count
at each $[e]$ with $e\ge d$. This transfers the conditions of the chain: the
blocks $[d],[d+2],\ldots,[t]$ lie in $\phi\le\phi'$, those strictly above
$[d]$ occur once, no $[l]$ with $l>t$ and $l\equiv d\pmod 2$ occurs, and the
multiplicity at $[d]$ is again $m$. The sign alternation along the string
transfers because $q=p$ on its blocks.

The case (4c) conditions transfer as well. The predecessor condition
(`StarChain.lower`) holds since $d=2$ or $[d-2]\in\phi\le\phi'$. In the first
case both formal values at length zero are one. In the second $q=p$ at
$[d-2]$. Either way the formal values of $q$ and $p$ at $d-2$ agree, also when
the GL pair is itself $[d-2]$. Since $q=p$ at $[d]$, the opposite-sign
condition of $C$ gives that of $B$. The multiplicity is unchanged, so it is
again even and greater than one.

## The even rule and ascent

Every block of $\phi'$ has positive length and a Weil class fixed by `dual`:
for $\phi$ this is a hypothesis, and for the GL pair it follows from
$n\in\mathbb N_{>0}$ and the self-duality of $b$. The class $\rho$ of $B$ is
that of $C$, hence fixed by `dual`. The values $q$ are by definition the
co-tempered values of $\xi$. Applying `MixedCharacterFamilyStatement` to $B$,
$\xi$, the given `EvenFamilyData` $D$ for $B$ and its rule `D.Rule ξ`, with the
positivity of the blocks of $\phi'$, the derivative criterion and case (4c)
for $B$, yields:

- the vanishing of the derivative of $\xi$ at $[d]$;
- a tail $\pi$ with `D.Tail ξ π`, which includes the membership of $\pi$ in
  the family of $D$;
- its ascent $\tau$, `B.ascendTail S π = some τ`, with
  `S.param τ = natBlocks (B.mixed …).blocks.base`;
- the formula `S.gen τ c e = JacquetBlocks.shifted (S.gen ξ) ρ (d+2) t c e`
  on the blocks of $\tau$.

## The base of the tempered label

The lemma `balance` applies `MixedReplacementStatement` to the replacement
data `C.mixed` with $k=m-2$, the dimension function one and the trivial type
test. Its hypotheses are the positivity and self-duality of the blocks, the
inequalities and parity of the chain, the count $m=(m-2)+2$ at $[d]$ (valid
since $m>1$), and the membership of $[t]$. Its second conclusion reads

$$
\operatorname{base}(C) + M = \phi + L,
\qquad M=(m-1)[d]+[t],
$$

where $L$ consists of $m-2$ copies of $[d-2]$ if $d>2$ and is empty
otherwise. The same lemma for $B$, using the positivity and self-duality of
the blocks of $\phi'$, gives $\operatorname{base}(B)+M=\phi'+L$ with the same
$M$ and $L$, because $B$ has the same $\rho$, $d$, $t$ and $m$. Therefore

$$
\operatorname{base}(B)+M = \operatorname{base}(C)+2(b,n)+M,
$$

and cancelling $M$ shows that the parameter of $\tau$ is
$\operatorname{base}(C)+2(b,n)$.

## The generator value at the GL pair

The pair $(b,n)$ is thus a block of $\tau$. The test in `shifted` at
$(b,n)$ requires $b=\rho$ and $d+2\le n+2$, that is $b=\rho$ and $d\le n$,
which the hypothesis excludes. Hence the formula returns the value of $\xi$:
the generator values of $\tau$ and $\xi$ agree at $(b,n)$.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`. The calculation concerns the parameters and the
unchanged generator in the proof of Lemma 7.6.2, pp. 135–136. With
$d=2x+1$ and $n=2\alpha+1$ the hypothesis $b\ne\rho$ or $n<d$ lies within the
case "otherwise" on p. 136. The parameter of $\sigma'_0$ is recalled on
p. 135 and case (4c) of Lemma 7.2.3 is on p. 125.
