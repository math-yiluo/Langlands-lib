# Incidence at a tuple of moving points

Ngô's proof of Proposition 5.7.2 in *Le lemme fondamental pour les
algèbres de Lie*, pp. 103–104, adds the codimensions of conditions at
marked points and then allows the points to move. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
This module states a pointwise form of this argument, including its
geometric inputs. It contains no proofs.

Let $X\to B$ be smooth of relative dimension one, and let $A\to B$ be
a parameter scheme with $A$ locally noetherian. Fix a map
$\operatorname{Spec}\Omega\to B$ from an algebraically closed field and
$n$ distinct $\Omega$-points of $X$ over it. Distinctness is injectivity
of the map from `Fin n` to the set of scheme morphisms. It allows two
geometric points with the same image in the underlying space of $X$.

`ConfigurationFieldStatement` asserts that this tuple descends to an
algebraically closed field $K$ embedded in $\Omega$, with a compatible
map $\operatorname{Spec}K\to B$, such that every $z\in A_K$ satisfies

$$
\operatorname{coht}(z)\leq\operatorname{coht}(\mathrm{pr}_A(z))+n.
$$

The field can be chosen by taking the image $c$ of the tuple in the
relative power $X^n_B$ and embedding an algebraic closure of $\kappa(c)$
in $\Omega$. Then $A_K$ is integral over the fibre at $c$ of
$A\times_B X^n_B\to X^n_B$. The other projection is smooth of relative
dimension $n$, giving the bound. For the empty tuple the relative power
is $B$. This construction explains why the choice of $K$ matters. An
arbitrary extension, for example the full field of definition of the
parameter, could increase coheight by more than $n$.

`blockProjection K J i` corresponds to the inclusion of polynomial
variables $j\mapsto (i,j)$. `BlockCoheightStatement` asserts that the
coheight at any point of the joint affine scheme dominates the sum of
the coheights at the $n$ projections. The affine scheme is a product
over $K$, so the binary product inequality can be iterated. The index
set $J$ can be any type in the indicated universe. For jets of length
$N$ in a space with coordinates $I$ one takes $J=I\times\mathrm{Fin}(N)$.

`MovingPointIncidenceStatement` starts with an $\Omega$-point $b$ of
$A$ and a tuple as above over its base point. Fix natural numbers $d_i$.
For every descent of the tuple to an algebraically closed $K$ as in the
statement, suppose there is a flat map from $A_K$ to a joint affine
scheme with $n$ blocks. At the scheme point $z\in A_K$ induced by $b$
and $K\to\Omega$, the image in each block must have coheight at least
$d_i+1$. Then the scheme point of $A$ induced by $b$ has coheight at
least $\sum_i d_i$. Indeed for the field supplied by the first statement,
flatness and the second statement give a lower bound $\sum_i d_i+n$
at $z$. The projection estimate cancels $n$. Coheights can be infinite,
but the cancelled quantity is finite.

For the application one uses the positive local defects as the $d_i$.
The simultaneous flat evaluation and the block bounds are hypotheses
here. Their geometric realizations require interpolation and the local
root valuation estimate, respectively.
