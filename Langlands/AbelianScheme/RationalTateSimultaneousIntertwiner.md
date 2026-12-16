# Descent of simultaneous intertwining equations

`RationalTateIsomorphism.exists_simultaneous_intertwiner` concerns the extended rational Tate Hom map
$$
 L\colon \mathbf Q_\ell\otimes_{\mathbf Q}\operatorname{Hom}^0(A,B)
 \longrightarrow \operatorname{Hom}_{\mathbf Q_\ell}(V_A,V_B).
$$
Suppose $V_A$ is finite dimensional, $L$ is injective and a linear isomorphism $g$ belongs to its range. There exists a rational morphism inducing a Tate isomorphism and intertwining every pair of rational endomorphisms whose Tate actions are intertwined by $g$. The new isomorphism may have a different Tate realization from $g$.

Choose $z$ with $L(z)=g$ and a basis of $\mathbf Q_\ell$ over $\mathbf Q$. Let $U$ be the rational span of the coefficients $c_i$ in the finite expansion $z=\sum_i b_i\otimes c_i$. This expansion shows that $z$ lifts to the scalar extension of $U$. Apply `PadicTensor.exists_bijective` to the composite of the extended inclusion with $L$. Openness of invertibility and rational approximation give $f\in U$ whose Tate map is bijective.

For any pair $x,y$ intertwined by $g$ on the Tate spaces, consider the rational linear map $D(h)=y\circ h-h\circ x$. Naturality of the difference map and injectivity of $L$ give $(1\otimes D)z=0$. Taking each basis coefficient commutes with this map, by tensor induction. Hence $D(c_i)=0$ for every $i$ and $U\subseteq\ker D$. This proves the equation for the same $f$ for every such pair, even for an infinite family of equations.
