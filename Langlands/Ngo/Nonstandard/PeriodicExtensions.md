# Picard products over fixed fields

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, the proof of Corollary 8.2.10 identifies the neutral factor of the local count using the quotient of two groups of integral points. Corollary 8.1.14 motivates keeping this factor in each extension degree. These lemmas implement that computation on the local Lie side of §8.8.7.

Let $P$ be Lie orbit and Picard data with coefficient field $\Omega$ and automorphism $\rho$. Suppose $\rho$ has fixed field $F$ and the integral Lang equations for the model $\mathcal J$ are solvable for every positive power of $\rho$. For smooth $\mathcal J$ with geometrically connected fibres, `PicardData.periodicExtensions` uses `PeriodicDescent.neutral_finite` and the projection to the Picard quotient for the neutral model $D^0$. It still takes finiteness of the twisted groupoids as a hypothesis. The projection has the prescribed neutral kernel by `periodicExtensions_hasNeutralKernel`.

For **any** extension data `A` with that kernel, if $E$ is a valued intermediate field with image the fixed field of $\rho^n$ for $n>0$, `Extensions.mass_eq_index_mul_stableCard` gives

$$
 A.\mathrm{mass}(n) =
 [D^0(\mathcal O_E):\mathcal J(\mathcal O_E)\cap D^0(\mathcal O_E)]
 \cdot \#\mathcal T_n.
$$

Here $A.\mathrm{mass}(n)$ denotes `A.powers.mass n hn` and $\#\mathcal T_n$ is the groupoid cardinality of the $n$th twisted action with trivial character. This follows by substituting `periodicKernel_index` into the defining product. The formula uses a relative index and needs no separate inclusion hypothesis on the two integral subgroups.
