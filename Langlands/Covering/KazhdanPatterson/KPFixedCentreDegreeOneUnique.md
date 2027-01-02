# Fixed-centre global correspondence for covers of degree one

`KPTraceCoverData.uniqueFiniteLift_degreeOne` proves the conclusion of
`KPFixedCentreIrreducibleMeticGlobalLiftStatement` in degree one, with the
cover data bundled in `KPTraceCoverData`. For rank $r+1$ with $r>0$ it
uses the given nonzero finite right-invariant quotient measure, a
split-centre-trivial cuspidal source spherical at infinity with irreducible
metic witnesses at every finite place, bicontinuous completion
identifications over the number field, and the prescribed compatible
characters $\chi,\Omega$. Of the three distinct places $a,b,w$ it uses
the supercuspidal witness at $a$ and the essentially square-integrable
witnesses at $b,w$.

The resulting genuine discrete subspace has central action $\Omega$ and
matches at every finite place. `HasUniqueFiniteLift` gives equality to
this subspace for each weak lift with the same central action and elliptic
components at $a,b$. In fact `degreeOne_weakLift_unique` proves equality
of **any** two weak lifts with that action, without the ellipticity,
sphericity or distinguished-place hypotheses for this uniqueness step.
The result is specific to covering degree one.

## Proof

The proof combines the degree-one quotient and character computations
with linear discrete Hecke isolation. `degreeOneAdelicEquiv_twisted`
checks the local coordinates. The field isomorphism agrees on the dense
image of the number field with the inverse of `adicComparison`, so they
agree everywhere. The determinant twist identification preserves the
matrix. The right coordinate of the local embedding and
`kpTraceLinearCoordinate.single` therefore give the usual matrix insertion
in the canonical group scheme model.

Let $U$ intertwine covered right translation with the canonical ordinary
action over projection. `degreeOne_map_weakLift` identifies the image of
any weak lift $X$ under such a unitary equivalence. Surjectivity of the
group equivalence preserves irreducibility under transport. At each
matching place take the actual irreducible metic witness $\pi$. Its
projection model `kpDegreeOnePullback` is a fixed-centre target by
`degreeOneTarget`. The action of $\Omega$ on $X$ lets us use
`globalLift_iff_target_isotypic`, giving a nonzero intertwiner into $X$
for this very model. Compose with $U$ and lift each local matrix through
projection. The insertion identity gives `HasKPLinearOccurrence` in
$U(X)$, hence `eq_cuspidalClosure_of_kpLinearOccurrence` identifies the
image with the canonical closure of the source.

`degreeOneCuspidalSubspace` is the inverse image of the ordinary
cuspidal closure under a specified unitary identification $U$.
For an intertwining $U$, `eq_degreeOneCuspidalSubspace` applies injectivity
of $U$ to the image equality, so every weak lift equals this inverse image.
The inverse equivalence from `exists_degreeOne_intertwiner` works for
all competitors at once. Injectivity on subspaces proves weak uniqueness.
Finally `exists_liftAway_degreeOne` gives two weak lifts with the same
prescribed central action, one matching off $b$ and the other off $w$.
Weak uniqueness identifies them. At $b$ use matching off $w$, and at
every other finite place use matching off $b$.
