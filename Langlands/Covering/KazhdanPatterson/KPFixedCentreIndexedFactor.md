# Local trace products indexed by a finite type

Let $p$ map a restricted product of groups $G_k$ onto a group $H$, and let
$v:I\hookrightarrow \{k\}$ select coordinates with $I$ finite.
`HasKPIndexedTraceFactor` expresses a trace identity for any family $f'$ equal
to a fixed family $f$ outside the image of $v$. At $v(i)$ take the central
average of the Schwartz–Bruhat function $a_i$ with central measure $\alpha_{v(i)}$
and character $\omega_{v(i)}$. For any trace value $z$ of this product in
the sense of `HasKPTraceValue`, the identity is

$$
z = \left(\prod_{i\in I} \operatorname{tr}\rho_i(a_i)\right)c.
$$

`HasKPFullProducts.exists_indexed_factor` obtains one scalar $c$ for all
these identities. It assumes that $f$ is restricted and all restricted
tuples for the given characters admit compatible full products. The action
is isometric with continuous orbits and trivial on the indicated central
subgroup. The quotient map is continuous and surjective. At each selected
coordinate the local model is admissible and irreducible and its occurrences
separate bounded operators. The local topological conditions needed for
Schwartz–Bruhat factorization, including total disconnectedness, apply on
the image of $v$.

The proof passes to the finite image $Y$ of $v$. The equivalence $I\simeq Y$
transports the measure, representation and local test at each coordinate,
preserving both the central average and the character distribution.
`HasKPFullProducts.boundedPatches` and `HasKPBoundedPatches.exists_scalar`
then give the formula for patches on $Y$. The hypotheses on $f'$ identify
it with the patch, and `Fintype.prod_equiv` returns the product indexed by
$I$. The scalar may vanish, and existence of a trace value for every test
is not required.
