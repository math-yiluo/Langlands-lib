# The hyperspecial Lie lattice under central projection

`HyperspecialTestStatement` gives the integral comparison used in removing
a central component of a Lie vector, as on p. 145 of Waldspurger. It is a
calculation for affine group schemes with specified integral coordinates.

## The model and the coordinates

Let $G$ be an affine group scheme over $R$. Use an embedding $f:F\to E$
of $R$-algebras, with $E$ a valued field, $R$ the integers for the induced
valuation on $F$, and $S$ the integers of $E$ over $R$. Lean uses
`Valuation.Integers` in both places, so the two rings need not be given as
subtypes. Write $\mathfrak g(A)$ for `Additive (lieKernel G A)`, the
kernel over $A[\varepsilon]/(\varepsilon^2)$ of reduction to $A$.
`modelLattice G F` is the image of $\mathfrak g(R)$ in $\mathfrak g(F)$.
In the hyperspecial application $G$ is the integral reductive model and
$E$ is a field over which its integral maximal torus splits over $S$.

Write $W_G$ for the identity cotangent module. A tangent vector $x$ over
$F$ gives an $R$-linear functional on $W_G$ by `Lie.kernelFunctional`.
`cotangentEval` composes with $f$ and extends it to an $S$-linear functional
on $S\otimes_R W_G$. `CotangentGenerators` specifies a family of forms on
tangent vectors, consisting of an additive family indexed by $X$ and a
family indexed by $I$, spanning this tensor product over $S$. In the split
root decomposition take the differentials of torus characters extended by
zero on the root spaces, together with the coordinates in the root lines
for chosen root vectors. The generation requirement expresses the use of
integral coordinates. The general criterion only requires a generating
family. It gives
$$
x\in\mathrm{modelLattice}(G,F)\quad\Longleftrightarrow\quad
v(c_{\rm tor}(x)(\chi))\le1\ \text{for all }\chi,\qquad
v(c_{\rm root}(x)(i))\le1\ \text{for all }i.
$$

## Comparison with the cover

Let $j:C\to G$ be a morphism of affine group schemes over $R$. Let $D$ be
a based datum, $X$ its character lattice, $I$ its root indices, $Z$ the
common root kernel on cocharacters and $P$ the integral coroot span.
Use generators $c$ for $G$ indexed by $X,I$ and $b$ for $C$ indexed by
$P^\vee,I$. Denote the actual differential `Lie.targetMapLinear j F` by
$J$. `CoverCoordinates` requires
$$
c_{\rm tor}(Jy)(\chi)=b_{\rm tor}(y)(\chi|_P),\qquad
c_{\rm root}(Jy)=b_{\rm root}(y).
$$
These are the equations for the simply connected cover with compatible
root vectors. `CenterCoordinates` requires the two equations
$c_{\rm tor}(z)(\chi)=a(\chi|_Z)$ and $c_{\rm root}(z)=0$ for the central
vector and its character evaluation $a:Z^\vee\to E$. The existence of
models, generating coordinates and compatibility with the morphism are
explicit geometric inputs. The result applies whenever they are given.

Assume $p$ is the prime residue characteristic of $E$ and the rank of
$D$ plus one is less than $p$. With $L_G,L_C$ the two model lattices,
the theorem gives $L_C=J^{-1}L_G$. If $a$ is positive, it gives
$z\in L_G$ and
$$
z+Jy\in L_G\quad\Longleftrightarrow\quad y\in L_C
$$
for every $y$. Thus the entire lattice unit is retained, including at
nonintegral translates. Positivity of the projected central component in
the torus correspondence is treated in [DescentValuation](DescentValuation.md).
The lattice comparison itself does not require the torus of a regular
semisimple element to be an integral torus of the model.

This is a derived integral criterion for the unit in the restricted use of
central projection. See J.-L. Waldspurger, *À propos du lemme fondamental
pondéré tordu*, `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§§4.1, 4.4, 5.7 and 6.3, pp. 141, 144–145, 157–158 and 172.
