# Full places and the exponent of torus components

`FullTorusComponentsStatement` supplies a uniform multiplicity for the
torus version of the construction in Arthur, *A stable trace formula
III*, §7, proof of Lemma 7.2, pp. 99–101. On p. 100 the number of
places is chosen to be a multiple of the order of an inner twist
invariant. When working with lifts to a torus, one can instead take
a multiple of the splitting degree. This degree stays constant in the
enlargement by copies of a full place.

Let $E/F$ be a Galois extension of number fields and $T$ a commutative
group scheme over $F$ which becomes a split torus over $E$. Write
$X=X_*(T_{\bar F})$ and $\widehat T=\operatorname{Hom}(X,\mathbb C^\times)$
with the topology of pointwise convergence. Put
$C=\pi_0(\widehat T^{\Gamma_F})$. Then $c^{[E:F]}=1$ for every $c\in C$.
For each finite place $v$ of $F$ with a unique prolongation to $E$
there is a unique isomorphism
$$
C \longrightarrow \pi_0(\widehat T^{\Gamma_{F_v}})
$$
which takes the component of every fixed point to its local component.
The local action uses `finiteDecomposition` and the same lattice $X$.

The action on $X$ factors through $\operatorname{Gal}(E/F)$. Its norm
annihilates representatives of torsion coinvariants, giving the degree
bound by duality. At a full place the local and global actions have
the same image, so the two fixed subgroups and their components agree.
No ellipticity hypothesis is required.
