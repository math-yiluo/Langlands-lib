# Affine tests for exactness of finite group schemes

Let $G \xrightarrow{i} H \xrightarrow{q} J$ be morphisms of finite locally free commutative group schemes over $S=\operatorname{Spec}R$. The two directions `FiniteDual.quotient_of_affineExact` and `FiniteDual.affineExact_of_quotient` relate `AffineFppfShortExact i q` to the following geometric conditions.

* The underlying arrow of $i$ over $S$ is a monomorphism.
* The arrow $q$ is flat, surjective and locally of finite presentation, and its kernel has the same range as $i$ on all schemes over $S$. This is `RelativeRoot.IsFppfQuotient` for the range of $i$.

These conditions express the exactness in J. Tate, *p-Divisible Groups* (1967), §1.3, printed p. 160, equation (1). Indeed $i$ is finite, so a monomorphism is a closed immersion here. Two monomorphisms with equal ranges on all tests represent the same subfunctor, identifying $G$ with the categorical kernel by Yoneda. Conversely a kernel inclusion has these properties. Faithful flatness gives flatness and surjectivity. Local finite presentation of $q$ follows from that of $H\to S$ and finite type of $J\to S$. The arguments below give the comparison with the particular algebra tests in `FiniteCartierDualExactnessStatement`.

## Recognizing a quotient

`quotient_of_injective_appTop` assumes the monomorphism and full kernel conditions and injectivity of $q^*$ on global functions. It suffices here that the three groups are finite, $G$ is flat and locally of finite presentation, and $H$ is locally of finite presentation over $S$.

Commutativity gives normality. By `exists_affine_quotient_of_finite_flat_normal_subgroup` there is an affine quotient $p:H\to Q$ which is finite and fppf. Since its kernel agrees with that of $q$, `FppfKernelFactorization.exists_mono_factor` gives a monomorphism $v:Q\to J$ with $v p=q$. The composite is finite and locally of finite presentation. Universal closedness descends along the surjection $p$, and local finite presentation descends along this finite faithfully flat map. Thus $v$ is a proper monomorphism and hence a closed immersion. Because $q^*=p^* v^*$ is injective, so is $v^*$. A closed immersion into an affine scheme with this property is an isomorphism. Consequently $q$ inherits the fppf properties of $p$.

## From algebra tests to schemes and back

For the forward direction, injectivity on affine tests gives a monomorphism by restricting to an affine cover of any test scheme. For the kernel condition it suffices to test the universal arrows from $G$ and $\ker(q)$, both affine. The resulting factorizations give the range inclusions after precomposition with any test point. Finally, present $J$ as an algebra spectrum and lift its universal point over a faithfully flat extension. Pullback on functions along this cover is injective and factors through $q^*$, giving the last hypothesis of the quotient criterion.

In the reverse direction, cancellation and the equality of ranges give the first two affine conditions. For $y:\operatorname{Spec}A\to J$, form $Y=H\times_J\operatorname{Spec}A$. Its projection to $\operatorname{Spec}A$ is finite and fppf by base change. Hence $Y$ is affine. Choose an isomorphism with $\operatorname{Spec}C$ over $S$ and use full faithfulness of `algSpec` to recover an $R$-algebra map $A\to C$ from that projection. The criteria for a spectrum map give faithful flatness and finite presentation of this very map. The projection to $H$ gives the lift, with the required equality supplied by the pullback square. This construction adapts the affine lifting argument of `Langlands.AbelianScheme.PDivisibleGroup`.
