# Hilbert 90 for geometric idèles

Let $F$ be a number field, $\Gamma=\operatorname{Gal}(\bar F/F)$ and
$B=\bar F\otimes_F\mathbb A_F$. For a finite extension $E\subset\bar F$,
`GeometricAdeles.upIdele` embeds $\mathbb A_E^\times$ into $B^\times$ by
identifying $\mathbb A_E$ with $E\otimes_F\mathbb A_F$ and extending the
first factor. This realizes finite-extension idèles inside the geometric
coefficients of the two-term resolution used in Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*, §3.5.
The vanishing below applies to stabilizers of permutation basis vectors in
that resolution.

## Descent

The tensor map is injective by flatness. In a basis of $\mathbb A_F$ over
$F$, the action of $\Gamma$ on $B$ acts on the coefficients. If a tensor is
fixed by $\operatorname{Gal}(\bar F/E)$ each coefficient therefore lies in
$E$ by infinite Galois theory. Applying this to both a unit and its inverse
gives `exists_upIdele`. The tensor formula for the action on $\mathbb A_E$
proves equivariance whenever the automorphism of $\bar F$ restricts to the
specified automorphism of $E$.

## Vanishing

`exists_unit_coboundary` considers a subgroup $H\leq\Gamma$ and a function
$z\colon\Gamma\to B^\times$ satisfying $z(gh)=z(g)g(z(h))$ on $H$. Suppose
some open neighborhood of $1$ lies in $H$ and $z$ is $1$ on it. Choose a
finite Galois $E/F$ whose fixing subgroup $N$ lies in this neighborhood.
Right multiplication by $N$ preserves $z$ on $H$. Since $N$ is normal,
left multiplication does too, so the cocycle relation implies that every
value on $H$ is fixed by $N$. Descent and injectivity give a cocycle in
$\mathbb A_E^\times$ for the image of $H$ in $\operatorname{Gal}(E/F)$,
which is $\operatorname{Gal}(E/K)$ for its fixed field $K$.

For this finite group, `idele_coboundary` first takes the cocycle modulo
$E^\times$. By `RelativeWeilGroup.exists_eq_div_of_cocycle`, the resulting
idèle-class cocycle is a coboundary. Lifting its primitive to an idèle $a$
and dividing by $g(a)/a$ gives a cocycle in principal idèles. Ordinary
Hilbert 90 gives $b\in E^\times$ as its primitive. The image of $ba$ in
$B^\times$ then has coboundary $z$ on $H$.
