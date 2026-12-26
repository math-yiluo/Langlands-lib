# Detecting outside invariance on finitely many tests

`adelicTypeLevel` proves `AdelicTypeLevelStatement`. The argument is an
auxiliary result for the compact type restrictions in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, volume II, X.5.3 and X.5.7.

Let $\tau$ be the chosen left type on the finite-dimensional space $E$.
For every vector $x$ in its span in a representation $\rho$ on $X$, there
is a linear map $\Phi_x$ from $\operatorname{End}(E)$ to $X$ satisfying
$\Phi_x(\tau(k))=\rho(k)x$. In fact the vectors admitting such a map form
a submodule. For a vector $x=L(v)$ in the image of an intertwiner, use
$B\mapsto L(Bv)$.

Among finite sets of tests in the specified type spans, choose one that
minimizes the dimension of the intersection of these kernels. Adding any
one further test preserves this intersection. Hence if the chosen tests
are fixed by $k$, then $\tau(k)-\tau(1)$ lies in every kernel, so all tests
of these types are fixed by $k$.

The subgroup `CanonicalSelectedTrace.outside K.L ∅` is compact: by the
field `away_eq` of `AdelicLevels` it is the image of the compact open
level `K.away ∅` under the continuous inclusion of the group away from
the empty set. With this compactness and the fields `compact` and
`eventual` of `K`, the exhaustion half of `adelicUnitTest` shows that each
of the finitely many witnesses has outside unit factors, in the sense of
`IsUnitOff K.L V`, for all sufficiently large finite sets $V$ of finite
places. The outside group embeds in the full compact and preserves each
such witness by left translation. Applying the preceding argument to
inverses gives the asserted uniform left invariance.

Finally a nonzero character value implies that the integrated operator is
nonzero, by `AdelicOmegaRep.character_of_integrated_smul`. Left invariance
of Haar measure in its scalar integral formula shows that the image
consists of fixed vectors, since the continuous dual separates points. Any
nonzero member of this image suffices.
