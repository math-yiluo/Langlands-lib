# Injectivity of local cohomology under the cocenter projection

`CocenterH1Statement` assumes `LocalCocycleComparisonStatement`. Let $F$ be a
nonarchimedean local field, $K$ a separable closure, and $H$ connected
reductive over $F$ with simply connected derived group $D$. For a torus
$T$ and an fppf quotient $q:H\to T$ by $D$, the statement asserts that
$$
   q_*:H^1(F,H)\longrightarrow H^1(F,T)
$$
is injective. Here `schemeH1Map` acts on the classes admitting a locally
constant cocycle representative on $\operatorname{Gal}(K/F)$.

The motivation is the twisting argument for injectivity in Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), proof of Theorem 1.2,
p. 370. There the nonarchimedean case is $p$-adic. The reduction here also
allows equal characteristic, using local vanishing for simply connected
groups in the premise. To detect equality of two classes with equal images,
one twists by a representative of the first class. Conjugation acts trivially
on the commutative quotient, so the difference class has trivial image there.
The kernel in the twisted group is a form of $D$, still simply connected.
After lifting a trivialization in the quotient over the separable closure,
the difference can be represented in this kernel. This explains why vanishing
for twisted kernels is relevant to injectivity on every fibre.
