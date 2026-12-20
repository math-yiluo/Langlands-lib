# A Levi direction for a toral Lie element

In Waldspurger, *Endoscopie et changement de caractéristique – intégrales orbitales pondérées*, §6.3, p. 1796, the roots annihilating the leading term form a Levi subsystem after forgetting the Galois action. `ToralLeviDirectionStatement` gives an integral criterion for this assertion, with a stabilizer condition useful in identifying the whole geometric centralizer.

Let $P$ be a reduced root datum with finite root set and finite free character and cocharacter lattices $X,Y$. Let $K$ be any field in which the order of the Weyl group $W$ of $P$ is invertible. For any evaluation $Z:X\to K$ linear over the integers, the statement asks for $\nu\in Y$ such that
\[
 \langle\alpha,\nu\rangle=0\quad\Longleftrightarrow\quad Z(\alpha)=0
\]
for every root $\alpha$. For every $w\in W$ fixing $Z$ under precomposition, it also requires $\langle w\chi,\nu\rangle=\langle\chi,\nu\rangle$ for all $\chi\in X$. The condition on the left of the displayed equivalence is equality in the integers, even when $K$ has positive characteristic. There is no assertion of rationality of this cocharacter for a Galois action.

The strengthening comes from averaging over $A=\operatorname{Stab}_W(Z)$. If a root vanishes on $Z$, its reflection belongs to $A$ and the orbit sum $\sum_{w\in A} w\alpha$ vanishes. Otherwise applying $Z$ to this sum gives $|A|Z(\alpha)\ne 0$. Thus an integral functional avoiding zero on the finitely many nonzero sums, composed with $\sum_{w\in A}w$ on $X$, has exactly the desired property. The perfect pairing realizes such a functional by a cocharacter. This reasoning also covers the zero vector and an empty root system.
