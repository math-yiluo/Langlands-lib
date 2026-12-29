# The order of the obstruction group

Arthur, *A stable trace formula II. Global descent formulas*, §6, p. 79, evaluates the scalar in (6.6) by an exact sequence of dual centres. This is the first part of that evaluation, through the cokernel on localization kernels.

For a map $f:A\to B$ of smooth absolute Galois modules over a number field, `Obstruction` is the quotient of $\Sha^1(B)$ by the image of $\Sha^1(A)$. Here $\Sha^1$ denotes the kernel of simultaneous localization. The class of a locally trivial cocycle in this quotient is zero exactly when `lifts` is nonempty, by `lifts_iff_mem_range`.

Let $X$ and $M$ be finitely generated abelian character groups with actions $\rho$ and $\sigma$ having open kernels. Take $p:X\to M$ equivariant and surjective. Suppose that every Galois-fixed element of $\ker p$ is torsion. Write $A=\operatorname{Hom}(M,\mathbb C^\times)$, $B=\operatorname{Hom}(X,\mathbb C^\times)$, $f=p^*$ and $K=\text{twists}(f)$. With the dual-centre expression `Coefficient.tauOne` for each factor, `tamagawa_order` proves that $K$ is finite and

$$
\tau(\sigma)\tau(\rho)^{-1}|K|=|\operatorname{Obstruction}(f)|.
$$

Indeed, sum the conjugates of an element of $\ker p$ over the finite group through which $\rho$ factors, using the quotient by its kernel. This sum is fixed and remains in the kernel of $p$, hence is torsion. Its class in coinvariants is the order of the finite group times the original class. This proves the hypothesis of `component_index`.

For injective $f$, exactness of the connecting map in `ParameterBoundary` gives $|K|=|\ker\Sha^1(f)|\,|\operatorname{im}(B^\Gamma\to K)|$ by the first isomorphism theorem. Multiply by the number of components of $A^\Gamma$ and use `component_index`. Factoring each localization kernel order by the image of $\Sha^1(f)$ gives the cross-multiplied identity. These order identities for `Nat.card` precede the finiteness argument. `componentDuality` and `kerOneFacts` give the positive finite orders needed to deduce finiteness of $K$ and divide in $\mathbb Q$.

The application to a specific centralizer still requires the character map and the fixed-vector hypothesis. Counting rational classes also requires the arithmetic comparison with the dual of this cokernel.
