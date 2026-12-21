# Multiplication on the relative homology complex

Let $g:H\to S$ be a smooth group scheme of pure relative dimension $d$. Choose a product presentation $W$ of $H\times_S H$ with projections $p,q$. Assume $S,H,W$ are separated of finite type over a field of positive characteristic different from $\ell$. Let $T=\mathbf 1_S(d)[2d]$, $C=g_!\mathbf 1_H$ and $A=g_!\mathbf 1_H(d)[2d]$.

`relativeTwistIso` is the isomorphism $t:C\otimes T\to A$ obtained from the exceptional projection formula, the left unitor and the pullback isomorphism for the Tate source. Given cap $c:A\otimes C\to C$ for the multiplication map $p\cdot q$, `capWithCoefficients` gives the composite
$$
A\otimes A\xrightarrow{1\otimes t^{-1}}A\otimes(C\otimes T)
\simeq (A\otimes C)\otimes T\xrightarrow{c\otimes 1} C\otimes T\xrightarrow{t} A.
$$

`RelativePontryaginStatement` asserts that $(p,p\cdot q)$ are again product coordinates and there is a unique morphism given by this construction. It is an automorphism of $A\otimes A$ followed by $\operatorname{Tr}_g\otimes\mathrm{id}_A$ and the left unitor. It admits a right inverse in the bounded constructible category.

The construction specializes Ngô, *Le lemme fondamental pour les algèbres de Lie*, pp. 117–118, §§7.4.2–7.4.3. The splitting follows from the trace presentation and the identity section. This statement supplies the product morphism only. In particular a right inverse does not by itself establish a unit law, associativity or the exterior algebra comparison on cohomology.
