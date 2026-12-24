# Change of normalization for the split middle block

`MixedMiddleFactorsStatement` isolates the scalar in the decomposition of
the intertwining operator in the proof of AGIKMS Proposition 4.5.2. This
module states the comparison without proving it.

## The two normalizers

Use the hypotheses and rows of `MixedMiddleHolomorphyStatement` up to the
rank equalities. In particular the distinguished summand has shape
$\phi_0\boxtimes S_2$ and the other summands are tempered. Write $P$ for
`hat.rep`, $R$ for `base.rep` and $Q$ for `tgt₀.rep`. The rows are attached
to the swaps of the complementary family, $\phi_0$ and the distinguished
summand respectively.

The operator `IsReferenceTwistedValue` applies the pinned pullback first.
Thus on the reversed pair the reference blocks are $(Q\circ\theta,
P\circ\theta)$, in that order. Their block actions identify them with
$(Q,P)$. `middleRefinement` splits the first position of this reversed
shape into two equal ranks and preserves the second as one block.
`middleBlocks` takes $(R,R)$ and $(P)$ in the two positions, and
`middleShifts` assigns $(-1/2,1/2)$ and $(0)$. These are the blocks used
when identifying the pulled-back inducing representations with the
original ones by their twisted automorphisms. Only the reference blocks
are used to compute the coarse normalizer.

For the transposition $w$ the refined permutation $\tau$ moves $P$ to
the front. Put $z=q_0-q_1$ for the difference of the two parameters on
the reversed shape. Writing $r(A,B;z)$ for the normalizer formed with
$A\times B^\vee$, the two functions being compared are

$$
 r_f = r(R,P;z-1/2) r(R,P;z+1/2),\qquad
 r_c = r(Q\circ\theta,P\circ\theta;z).
$$

The factor multiplying the refined **normalized** operator is $r_f/r_c$,
since the integral is divided by $r_c$ on the coarse side.

## The regularity assertion

`MixedOperators.IsRefinementUnit` uses the inversion products of
`NormalizedIntertwining.NormalizingFactor`. Write $r_f=N_f/D_f$ after
restriction to `refinedParameter` and $r_c=N_c/D_c$. For each choice of
refined inversion factors there must be reference inversion factors and
regular functions $a,b$ of the coarse parameters, both nonzero at the
specified point, such that

$$
 a N_c D_f = b N_f D_c
$$

on a nonempty open set where $N_f$ is nonzero. For the mixed comparison
the specified point is zero. The open set need not contain zero. This
formulation permits cancellation before evaluating the operator, even
when an individual factor has a zero or pole there.

## Origin of the assertion

AGIKMS use Lemma 1.7.3 for the scalar in the two exchanges. On the
parameter side the two shifts of the swapped base have the same
infinitesimal character in direct sum as the swapped distinguished block.
Indeed the additional two-dimensional factor restricts to the weights
$-1/2,1/2$. Tensoring with the dual complementary parameter preserves this
equality, and the pair of shifts is preserved by conjugate duality. The
lemma gives a holomorphic quotient of Arthur gamma factors with nonzero
special value. Translating this argument to the GL normalizers requires
compatibility with pair factors and multiplicativity on direct sums.
The quotient depends rationally on the single spectral coordinate
$|\mathfrak o_E/\mathfrak p_E|^{-z}$. Cancelling common factors at the
coordinate $1$ explains the regular numerator and denominator in the
statement. These translations are included in the assertion. It does
not prescribe the sign of the value.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Lemma 1.7.3, p. 26, and the proof of Proposition 4.5.2, p. 96,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
