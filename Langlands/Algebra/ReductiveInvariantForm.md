# A nondegenerate form on a real Lie algebra with central radical

Let $\mathfrak g$ be a finite-dimensional real Lie algebra with central radical.
The projection $P$ of `ReductiveCenterProjection` is the identity on the center
and has the derived ideal as its kernel. Given a basis of the center,
`reductiveInvariantForm` defines the form

$$
B(x,y)=\kappa(x,y)+\sum_j (Px)_j(Py)_j
$$

where $\kappa$ is the Killing form. The two summands are symmetric. A Lie
automorphism fixing the center pointwise preserves the Killing form and leaves
the central projection unchanged, so it preserves $B$.

If $B(x,y)=0$ for every $y$, evaluation at $y=Px$ shows that the sum of squares
of the coordinates of $Px$ vanishes. The Killing term at $Px$ vanishes because
the center is the Killing radical. Thus $Px=0$ and $x$ pairs to zero under the
Killing form. By symmetry of the Killing form, $x$ lies in its radical, which
is the center. The projection is the identity there, so $x=0$. Symmetry gives
nondegeneracy in the other variable.

The equivalence `reductiveToDual` sends $x$ to $B(x,-)$. For a Lie
automorphism $e$ fixing the center pointwise, `reductiveToDual_symm_apply_fixed_iff`
identifies the annihilator of $\operatorname{im}(e-1)$ with the fixed space of
$e$. If $x$ is fixed then $B(x,ey)=B(x,y)$. Conversely, if $B(x,-)$ annihilates
the image, invariance gives $B(ex-x,ey)=B(x,y)-B(x,ey)=0$ for every $y$.
Surjectivity of $e$ and nondegeneracy give $ex=x$.
