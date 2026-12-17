# Single complexes in the middle heart

`lisseHeart` proves `LisseHeartStatement`. Let $d$ be the relative dimension
of the smooth irreducible affine scheme over a finite field or its
algebraic closure, with $\ell$ invertible. Lisse sheaves here are locally
free modules over the condensed $\overline{\mathbf Q}_\ell$ coefficients.
The ordinary upper bound in degree $-d$ puts $M[d]$ in the middle upper
half by `le_of_ordinary`.
To prove the lower bound, shift a test map into this single complex by
$-d$. Its source then has middle upper bound $d-1$, and the target is $M$
in degree zero. The map vanishes by `smoothOrthogonality`.

Conversely, `ordinary_of_ge` bounds the ordinary cohomology of a perverse
object below by $-d$. Since the dimension equals $d$, `lisseSupportBound`
bounds it above by $-d$ under the lissity hypothesis. The ordinary derived
category therefore supplies an isomorphism with a single complex. Applying
cohomology to this isomorphism transfers local freeness to its coefficient
sheaf $M$.

The degree-zero cut `hasMiddleCut` gives the middle t-structure, whose
heart is abelian by `abelianHeartFullSubcategory`. For a simple object
the isomorphism above makes $M[d]$ simple in the heart.
In particular $M$ cannot be zero. For a nonzero monomorphism $f:N\to M$
with $N$ lisse, the shifted morphism is nonzero by faithfulness of the
single functor. It is epic in the abelian heart because its target is
simple. By `locallyPresentedCokernel` and local freeness of locally
finitely presented modules over the given field coefficients on a
noetherian space, the cokernel of $f$ is lisse. Thus its shifted projection
is a morphism in the heart. This projection kills the shifted morphism and
must vanish. By faithfulness the projection $M\to\operatorname{coker}(f)$
vanishes on sheaves, so $f$ is epic and hence an isomorphism.
