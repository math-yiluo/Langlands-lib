# Fixed roots and parities for a based involution

`Langlands.Stabilization.Descent.descentInvolution` proves
[`DescentInvolutionStatement`](DescentInvolution.md), the root datum
calculation for the path and fork cases of Mœglin–Waldspurger III.6.1.
The proof works for a finite reduced root datum with symmetric simple
Cartan matrix. It uses the action of the involution $\sigma$ on root
indices, with the given preservation of the base and pairings. It requires
no extension of $\sigma$ to the ambient character lattice.

## Reflections and height

Write $C(x,y)=\langle\alpha_x,\check\alpha_y\rangle$ and let $s_i$ denote
reflection at $i$. Both $C(s_i x,y)$ and $C(x,s_i y)$ equal

$$
C(x,y)-C(x,i)C(i,y).
$$

`BasedInvolution.symmetry` uses `RootPairing.Base.induction_reflect` twice.
First it proves symmetry with every simple $y$ simultaneously, then with
arbitrary $y$. At each step the two factors in the correction term can
be reversed by the symmetry already established. Negating the root
negates both pairings. Mathlib's list of possible ordered pairs of
Cartan integers for reduced crystallographic systems now gives
$-2\le C(x,y)\le 2$. The extreme values force equal or opposite roots,
respectively for $2$ and $-2$, by `pairing_two_two_iff` and
`pairing_neg_two_neg_two_iff`.

The reflection formula also shows that $\sigma s_i x$ and
$s_{\sigma i}\sigma x$ have the same pairings against every coroot.
Pairing with the coroots of these two indices proves equality. This is
`mapReflect`. Since the height changes by $-C(x,i)\operatorname{ht}(i)$
under reflection at $i$, and all simple roots have height one, induction
also gives $\operatorname{ht}(\sigma x)=\operatorname{ht}(x)$.

## Descent on fixed roots

`fixedInduction` proceeds by strong induction on the height of a positive
fixed root $x$. Choose a simple $i$ with $C(i,x)>0$. If $i=x$ the root is
fixed simple. Otherwise the bound and equality criterion give $C(i,x)=1$,
and $s_i x$ is positive of height one less. If $i$ is fixed, $s_i x$ is
fixed too, so the induction applies directly.

For $j=\sigma i\ne i$ we also have $C(j,x)=1$. The simple roots $i,j$
have nonpositive pairing.

* If $C(i,j)<0$, the root $s_i j$ pairs with $x$ by $1-C(j,i)\ge 2$.
  Hence $s_i j=x$ and $C(j,i)=-1$, giving
  $\alpha_x=\alpha_i+\alpha_j$.
* If $C(i,j)=0$, then $C(s_i x,j)=1$, so $s_i x\ne j$. Thus $s_j s_i x$
  stays positive and has height two less than $x$. The two reflections
  commute, and $\sigma$ exchanges them. Their product is an involution
  commuting with $\sigma$, so the smaller root is fixed and applying the
  product again returns $x$.

Negation commutes with $\sigma$ by `mapReflect` at $i=x$. This extends
the induction to negative fixed roots.

With no fixed simple root, only the two cases for exchanged simples
occur in the positive induction. In `fixedSum` the adjacent case gives
the required sum immediately. For the commuting case, apply $s_j s_i$ to
both summands of the smaller root. Linearity and commutation with
$\sigma$ preserve the form $\alpha_y+\alpha_{\sigma y}$. Negate both
summands for the negative case.

For fixed $y$, `fixedEven` extends evenness of $C(i,y)$ on fixed simples
to all fixed roots. A single fixed reflection subtracts a multiple of
such an even pairing. The adjacent sum pairs to $2C(i,y)$, and the
commuting pair changes the pairing of a fixed $z$ by
$-2C(z,i)C(i,y)$. Negation preserves parity. Applying this result in
both variables reduces the assertion for at most one fixed simple to
$C(i,i)=2$.

## Orthogonal simple orbits

Suppose every moved simple root is orthogonal to its mate. Set
$Q(x)=C(x,\sigma x)$. For a simple $i$ the value $Q(i)$ is $2$ or $0$.
A fixed simple reflection preserves $Q$. For a moved simple $i$ the
reflection formula and $C(i,\sigma x)=C(x,\sigma i)$ give

$$
Q(s_i x)=Q(x)-2C(x,i)C(x,\sigma i).
$$

Since $Q(-x)=Q(x)$, `twistedEven` obtains evenness for every root by
reflection induction. A moved $x$ excludes $Q(x)=2$. The value $-2$
would give $\alpha_{\sigma x}=-\alpha_x$, contrary to height preservation
and the nonzero height of every root. Hence $Q(x)=0$ for moved $x$.

Finally $F(x,y)=C(x,y)+C(x,\sigma y)$ is symmetric and
$F(s_i x,y)=F(x,y)-C(x,i)F(i,y)$. Thus `evenOrbitLeft` and symmetry
reduce evenness to two simple arguments. If either is fixed the sum is
a double. If both move and there is at most one moved pair, they are
equal or exchanged. The two terms are then $2$ and $0$ in some order.
