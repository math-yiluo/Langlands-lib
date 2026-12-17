# Splitting the nilradical trace under the Cartan involution

For a theta-stable parabolic $Q$, `compactNilSpace` is the inverse image of the ambient nilradical under the inclusion of the complexified compact Lie algebra. The adjoint action of an element $Y$ of the compact Levi algebra restricts to `compactNilAd Y` on this space.

The addition map from the product of this space and the noncompact nilradical to the full nilradical is bijective. Indeed, its summands have opposite eigenvalues under the Cartan involution $\theta$, and every nilradical element $x$ splits as $(x+\theta x)/2+(x-\theta x)/2$ by stability under $\theta$. Addition intertwines the product action with the nilradical action. Trace invariance under conjugation and additivity on a product give `nilradical_trace_split`,
$$
\operatorname{tr}_{\mathfrak u}(\operatorname{ad}Y)
=\operatorname{tr}_{\mathfrak u\cap\mathfrak k}(\operatorname{ad}Y)+\mathrm{transferTrace}(Y).
$$
Here the second term uses the infinitesimal determinant on the noncompact nilradical.

Under `HasRootGeometry`, the character grading has the compact Levi image as its zero part by `levi_eq_ker` and `compactLift`. Its positive part in the compact Lie algebra is `compactNilSpace`. Inclusion sends each positive eigenspace into the corresponding ambient eigenspace. In the other direction $x\mapsto(x+\theta x)/2$ preserves the degree because the grading element is fixed by $\theta$. This projection fixes every compact vector, so the ambient positive part intersects the compact algebra in precisely the compact positive part. These identifications allow the two trace terms to be computed using simultaneous gradings.
