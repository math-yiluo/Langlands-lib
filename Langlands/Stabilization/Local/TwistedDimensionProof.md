# Bounding the local quotient by rational twisted orbits

`Twisted.twistedDimension` proves `TwistedDimensionStatement`. Write
$P$ for `A.P.value`, $Q_y$ for the quotient by vanishing near $y$ and
$B$ for the rational twist. The proof builds an `OrbitalSpace` for the
normalized source tests and applies `OrbitalSpace.fiberDimension`.

## Action and character

On the rational points of the Levi in the base-point chart use the left
action $g\cdot x=B.\mathrm{conj}(g^{-1},x)$. The inverse changes the
order in the right conjugation law. The action is continuous by continuity
of inversion, multiplication and the algebraic automorphism on points.
The rational point group is locally profinite, so van Dantzig's theorem
gives a basis of open subgroups at the identity. `smooth_source` uses this
basis and continuity of $\omega$ to obtain local constancy, first for its
complex values and then for the map into $\mathbb C^\times$.

Fix a regular $p$ and let $H$ be its neutral rational centralizer. For
$f'(x)=f(g\cdot x)$, `normalized_pull` compares the two integrands on
$H\backslash M(F)$. When $\omega$ is trivial on $H$, one has

$$
 W_{f'}(Hu)=\omega(u) f(B.\mathrm{conj}(ug^{-1},p))
           =\omega(g) W_f(Hug^{-1}).
$$

Otherwise both `weightedOrbit` functions are zero by definition. The
compatibility field `m.compat.right_invariant` makes right translation by
$g^{-1}$ measure preserving on this quotient. Integrating and multiplying
by the same square root of the discriminant gives covariance with scalar
$\omega(g)$. The regular evaluations separate orbital classes by
`orbitalQuotient`, so this covariance holds for the class map itself.
In `normalized_fibre`, invariance of $P$ puts every conjugate of $p$ in
its fibre. A test vanishing on that fibre therefore has zero evaluation.

## Counting the orbits

Let $q$ be the orbit quotient for the left action above. By
`JordanParameter.preimage`, each fibre consists of all points over its
semisimple parts, including the possible unipotent factors.
`OrbitRepresentatives.finiteOrbits` supplies a finite covering family for
this full set. For **any** such covering set $R$ the proof gives
$q(P^{-1}(y))\subseteq q(R)$, using the inverse of each conjugating
element as a witness for the left action. This first gives the finiteness
needed in `OrbitalSpace`.

`OrbitalSpace.fiberDimension` with `Distribution.finiteOrbitCharacterTests`
now yields finite dimension and the first inequality in

$$
 \dim_{\mathbb C}Q_y \leq |q(P^{-1}(y))| \leq |q(R)| \leq |R|.
$$

The last two inequalities use the same inclusion and the cardinality
bound for a finite image. `nhdsSet_singleton` identifies the filter in
`regularNear` with the one used by `classFilter`.
