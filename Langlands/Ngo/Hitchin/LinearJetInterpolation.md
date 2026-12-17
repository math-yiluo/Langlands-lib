# Uniform interpolation for linear coefficient families

`Langlands.Ngo.Hitchin.linearJetInterpolation` proves
`LinearJetInterpolationStatement` from `Langlands.Ngo.Hitchin.JetInterpolation`.
This is the simultaneous restriction input in Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), proof of
Proposition 5.7.2, printed p. 103 (source `ngo-2010-fundamental-lemma-published`).
The statement uses a common jet length $N$ and expresses surjectivity by
prescribing every coefficient of every coordinate below degree $N$.

## The bound

Let $X$ be a smooth proper geometrically connected curve over $k$.
The linear structure on $c_D$ describes its points over each $X$-scheme
by sections of the pullbacks of the finitely many bundles
$F_a\otimes D^{\otimes e_a}$, with $e_a>0$.
For each $F_a$, `CurveTruncatedDisc.uniformRestriction` gives an integer
$d_a$ such that restriction of $F_{a,K}\otimes M$ to $n$ disjoint
length-$N$ discs on $X_K$ is surjective for $\deg M\ge d_a+nN$.
Choose any upper bound $b$ for the finite range of $a\mapsto d_a$.
For $n\le r$ and $N\le L$, the single bound
$$
\deg D\ \ge\ \max(0,b+rL)
$$
ensures that $\deg((D^{\otimes e_a})_K)=e_a\deg D\ge d_a+nN$ for every $a$.
`JetLifting.power_degree` proves the power formula by induction using
additivity of degree. `coefficient_bound` recovers the field homomorphism
from the given map of spectra and uses invariance of degree under field
extension. `tensorComparison` identifies the tensor of the pulled-back
bundles with the pullback of the sheafified tensor in the linear structure.

## Restriction to the discs

`JetLifting.cut` restricts a formal disc to
$\operatorname{Spec}(K[[z]]/(z^N))$ and switches the pullback factors to
work on $X\times_k\operatorname{Spec}K$. These maps are closed immersions
over $K$. Any prime of the quotient pulls back to a prime containing $z$,
hence to the origin. If two images met, the corresponding $K$-points on
the base change would have the same underlying point. Since $K$ is
algebraically closed and the curve is of finite type, the two $K$-points
would coincide. Projection to $X$ would contradict distinctness of the
centres. This argument also covers the empty disc when $N=0$.

For each disc, `coordinates` extends the prescribed coefficients by zeros
to power series. Evaluation at these series gives a point of affine space
over the whole disc. Composing with the inverse of the supplied
trivialization gives `arc`. Its restriction defines a point of $c_D$ over
the truncated disc. This construction allows an arbitrary trivialization
over the disc.

`liftPulled` transports the restriction result through the pullback
composition isomorphisms. `liftPoints` applies it componentwise and uses
naturality of `LinearStructure.equiv` to recover a single point of $c_D$
over the base change with all the prescribed restrictions. In `interpolate`,
pullback symmetry turns this point into the required parameter.
`localArc_coeff` applies the original trivialization to the two matching
restrictions. On each coordinate the difference of the resulting series
is divisible by $z^N$, so all coefficients in degrees $m<N$ agree.
This yields the required equality of `jetTuple` with the prescribed tuple.
