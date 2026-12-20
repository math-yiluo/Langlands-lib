# Extracting an ordinary Whittaker coefficient

`ordinaryCoefficient` proves `OrdinaryCoefficientStatement`. Fix one
occurrence $a$ and write $W_a$ for the space of $(U,\chi)$-equivariant
linear forms on $\pi_a$. We compute the character $\Theta_a$ on the
normalized compact type test $f_n$ of `WhittakerLattices` in two ways.

## The compact trace

Apply `Generic.compactTrace` with the given approximation, stability and
multiplicity bound. The identity endomorphism preserves every compact type
space and acts on every Whittaker functional by the scalar one. Thus
`BaseChange.twistedDistribution_one` gives, for all sufficiently large $n$,

$$
\Theta_a(f_n)=\begin{cases}1 & W_a\ne 0,\\ 0 & W_a=0.\end{cases}
$$

This is the multiplicity because any nonzero element of $W_a$ spans it.

## Isolating the regular term

Let $V$ be the neighborhood of zero supplied by `CharacterGerm.AtOne`
for $a$. Write $L_n=t_nL$ and $S_n=t_n^{-2}x+L_n^\perp$. By `orbitCell`,
$L_n$ is eventually compact open and contained in the intersection of
$V$ with the source of the chart $e$. The orbit patch and square
homogeneity give $D_{r_0}(\mathbf 1_{S_n})=1$ for all large $n$.
The vanishing conclusion of `orbitCell` applies to every other regular
distribution and every lower distribution since each is square homogeneous
and its support avoids $x$. Both index sets are finite, so `eventually_all`
gives simultaneous vanishing. The bound on $n$ may depend on $a$.

Choose $n$ large enough for all these conclusions, the compact trace formula
and the common phase hypothesis. Apply `latticeTest` to the conjugation
pullback of $f_n$ specified by that hypothesis, with center $t_n^{-2}x$.
It gives a test $\varphi$ supported in $L_n$ with
$\widehat\varphi=\mathbf 1_{S_n}$ and a test $b$ supported in $e(L_n)$
agreeing with $\varphi$ in the chart. These support inclusions give
`InChart e φ b` and allow the expansion on $V$.

The lattice test lemma gives equal values on the conjugation pullback
and on $b$ for every conjugation-invariant distribution. The character
has this invariance by `Character.distribution_isConjugationInvariant`
with the given right-invariant Haar measure. Consequently

$$
\Theta_a(f_n)=\Theta_a(b)
=\sum_r c_{ar}D_r(\widehat\varphi)+\sum_j b_{aj}E_j(\widehat\varphi)
=c_{a r_0}.
$$

Comparing with the compact trace gives the claimed indicator for $a$.
