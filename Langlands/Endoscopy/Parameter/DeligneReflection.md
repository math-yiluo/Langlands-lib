# Sesquilinear duality for tempered parameters

For a nonarchimedean parameter $\phi$ on $W\times\mathrm{SL}_2(\mathbb C)$
write $R$ for its action via the specified coordinate realization $e$.
Given a conjugate-linear equivalence $B$ from the representation space
to its complex linear dual, `DeligneReflection` is the condition
$$
  B(R(w,\bar s)x)(R(w,s)y)=B(x)(y)
  \qquad (w\in W,\ s\in\mathrm{SL}_2(\mathbb C)).
$$
Here the bar conjugates each entry. This internal definition isolates
the symmetry needed for complex conjugation of Weil–Deligne local
factors. It places no positivity requirement on $B$.

## Construction

`DeligneReflection.of_tempered` constructs such a $B$ on `wdCoordinates`
for every `TemperedL` parameter. By `deligneCompact_unitary`, take a
compact subgroup $K$ of unitary matrices in the Deligne factor such
that any algebraic subgroup containing $K$ is the whole factor.
Polynomial matrix entries give continuity of the Deligne action, also
for the inverse by composing with inversion. The closure of the image
of $W\times K$ is compact since it lies in the product of the compact
closure of the Weil image and the compact image of $K$.
`WeilSpectrumProof.exists_core_of_isCompact` gives an invariant positive
Hermitian form $h$ by averaging.

Use the Riesz equivalence for $h$ after the action of `normReversal`,
the matrix $j=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
This gives
$$
 B(x)(y)=h(R(1,j)x,y).
$$
For $s\in K$ the inverse is both the adjugate and the conjugate
transpose. Comparing entries gives $j\bar s=sj$. The invariance of $h$
then gives the required identity for $w\in W$ and $s\in K$.

For $w=1$ the elements $s$ satisfying the identity for all $x,y$ form
a subgroup. Move the action on the second argument to the other side
by inversion. For fixed $x,y$ the two scalar functions
$$
 B(R(1,\bar s)x)(y),\qquad B(x)(R(1,s^{-1})y)
$$
are regular. Indeed, linear tests of the representation matrix are
regular by expansion in matrix units. In the first expression,
conjugation of a regular function evaluated at $\bar s$ conjugates the
polynomial coefficients. In the second, inversion is regular. The
subgroup is therefore the whole Deligne factor by the property of
$K$. Composing with the already established Weil invariance proves the
joint identity.

## Weil action and monodromy

`DeligneReflection.weil` specializes to the real diagonal attached to
a `WeilNorm`. Entrywise conjugation fixes this diagonal, so moving the
second action across gives the inverse Weil action on the right.

`DeligneReflection.monodromy` specializes to the upper unipotent
one-parameter group $u(z)$. Its inverse is $u(-z)$. Differentiate
$$
 B(R(1,u(\bar z))x)(y)=B(x)(R(1,u(-z))y)
$$
at zero. `hasDerivAt_root_linear` expands linear tests in matrix units
and applies `hasDerivAt_rootAction` entrywise. On the left `HasDerivAt.conj_conj`
handles the two conjugations. On the right the chain rule contributes
a minus sign. Uniqueness of the derivative gives
$B(Nx)(y)=-B(x)(Ny)$ for the realized Deligne monodromy $N$.
