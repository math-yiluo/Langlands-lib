# Simple poles over the inertia fixed field

Write $L$ for the inertia fixed field, $\nu$ for the extension of the
normalized additive valuation to the separable closure and $K_L$ for
the integral points of the Levi model over $L$. For a pinned Levi with
an integral model, the quotient acting on its pinning is trivial on
inertia. Thus `unramifiedUpper` realizes the chosen upper root coordinate
$u$ over $L$. Its difference law is $u(s)^{-1}u(t)=u(t-s)$, and the
comparison with the integral geometric root map gives
$u(s)\in K_L$ exactly when $\nu(s)\geq 0$.

This extends the support calculation for the exceptional pair in
Halleck-Dubé, Lemma 16.21, pp. 159–160. Assume `PoleTarget` for the
geometric image of $g\in M(L)$, with regular toral parameter, integral
target, discriminant order two and chosen root value of valuation at
least one. Let $z=\operatorname{Ad}(g)x_L$. For the integral Levi and
the chosen root maps and lift, `PoleTarget.support_iff` says

$$
\operatorname{Ad}(w^{-1})z\in\mathfrak m(\mathcal O_L)
\quad\Longleftrightarrow\quad
w\in\bigcup_{a\in T(L),\ \nu(s)+1\geq 0} a\,u(s) K_L.
$$

Here $T(L)$ denotes the image in the Levi under the pinned inclusion.

For the forward direction, realize $g$ and $w$ together at a finite
unramified stage covering the quotient and splitting the torus.
Both Lie lattices are detected in the geometric lattice, so the
finite-stage support theorem applies. Extend its torus point along the
field inclusion and view its residue pole representative in $L$.
Unramifiedness makes the simple-pole bound independent of the
uniformizer at the stage. Geometric comparison of integral points
then gives the asserted coset membership.

Conversely, take a finite unramified stage containing $s$ by adjoining
the parameter and taking a finite Galois extension inside $L$. Enlarge
it to realize $g$ and cover the quotient. The displacement of the
stage target by the inverse upper point is the product of $s$ and a
stage uniformizer times an integral Lie vector. This proves integrality
there and hence over $L$. The torus fixes the target by the diagonal
centralizer computation, and integral points preserve the lattice.
