# Rational multiplicity at an elliptic point

Let $G$ be connected reductive over a number field $F$ with simply connected derived group $D$. Fix a rational point $x$ in the geometric conjugacy class $z$ with connected reductive point centralizer $i:I\to G$. Assume `IsElliptic hI hG i`, the vanishing of the invariant cocharacters of the relative dual centre.

`CocenterHasseDuality` specifies the input from reductive Hasse duality. For each torus quotient $q:G\to T$ by $D$ it asks for the three dualities for $G,I,T$, finiteness and compatibility at the torus target for $q$ and $qi$, exactly as in `TorusTargetHasseDuality`. The existence of this quotient and compatibility for $i$ will be needed to use this input.

Let $B$ be the fibre of localization on rational classes in $z$ over the adelic class of $x$. Put $R=\ker[\ker^1(F,I)\to\ker^1(F,G)]$ and let $K$ be `kottwitzGroup hI hG i`. Let $C$ be the cokernel of the map of Hasse kernels from the dual centre of $G$ to that of $I$.

`EllipticMultiplicityStatement` asserts that $B,R,K$ are finite, that $B$ is in bijection with the complex additive characters of $C$, and that
$$
|B|=|R|,\qquad \frac{|B|}{|K|}=\frac{\tau_1(G)}{\tau_1(I)},\qquad
\tau_1(I)|R|=\tau_1(G)|K|.
$$
Here $\tau_1$ means the dual-centre factor `relativeTamagawa`. The ratio is in the rationals and the cleared equality is in the reals for use with `Elliptic.CentralizerCount`.

This is the pointwise multiplicity calculation of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.6, (9.6.2)–(9.6.3) and p. 395, expressed at the actual rational centralizer. Comparing the data for different inner forms and interpreting the factors as volumes are separate steps.
