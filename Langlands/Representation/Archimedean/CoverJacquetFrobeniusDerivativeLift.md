# Smooth Frobenius lifts from compact derivative bounds

Fix a minimal pair of a group of inner type, a finite central cover, an
irreducible unitary representation and a Jacquet eigenquotient. Write $c(v)$
for the compact Frobenius function of a compact-finite vector $v$. Assume a
finite family of compact right derivative words $w_a$ satisfies

$$
\|v\| \le C\left(\sum_a \|D_{w_a}c(v)\|_{L^2(K)}^2\right)^{1/2}.
$$

`exists_frobeniusSectionEvaluation_of_derivativeBound` gives a smooth section
at the Hermitian dual exponent with Frobenius evaluation $x$ whenever the
compact inverse orbit of $x$ is smooth. For a target pair with trivial split
part and full covering Levi, `surjective_frobeniusSmoothLift_of_derivativeBound`
then gives surjectivity. The estimate is a hypothesis at the chosen exponent.

The argument derives this criterion from `CoverJacquetFrobeniusDerivativeFactor`
and `CoverCompactRightWordHaar`. The bounded equivariant factor maps $x$ into
a tuple of Haar classes. Each coordinate has a smooth representative $f_a$.
Indeed compact left derivatives of the inverse orbit are again inverse orbits,
by commutation with right translation. Applying the factor to their values at
the identity gives the derivative family used in
`coverCompactL2DerivativeRepresentative`.

Integration by parts transfers each test derivative onto $f_a$. The function
`frobeniusDerivativeReconstruction` sums
$(-1)^{|w_a|} D_{\mathrm{rev}(w_a)} f_a$ over the tuple. Its pairing with
$c(v)$ equals the pairing of $x$ with $v$ in the same order.
Orthogonal projection onto the Haar closure of the compact picture
preserves these pairings since each $c(v)$ belongs to that picture. The
projection commutes with compact left translations and hence preserves
smoothness by `coverCompactL2SmoothMap`. Minimal compact covariance now gives
a section. Its evaluation equals $x$ by the Frobenius integral formula at the
identity and density of compact-finite vectors. Finally every section of the
full target pair is determined by its value at the identity via the inverse
orbit formula.
