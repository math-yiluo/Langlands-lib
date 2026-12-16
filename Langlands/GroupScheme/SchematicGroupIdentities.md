# Detecting group identities on a schematically dense family

`Langlands.GroupScheme.SchematicGroupIdentitiesStatement` concerns a
quasi-compact schematically dominant morphism $b:T\to S$ and a flat group
scheme $H$ over $S$.

* If $H$ is separated over $S$ and $H_T$ is commutative, then $H$ is
  commutative.
* If $G$ is a separated group scheme over $S$ and an $S$-morphism
  $f:H\to G$ becomes a group homomorphism over $T$, then $f$ is a group
  homomorphism. The Lean predicate `IsMonHom` expresses preservation of
  the unit and multiplication.

These are consequences of the persistence of schematic dominance under
flat base change for a quasi-compact morphism. The relevant sources of
the identities are $S$ and $H\times_S H$, both flat over $S$.

The motivation comes from Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §2.1, pp. 29–30. For the first assertion one can test commutativity
of a smooth separated family of centralizers on a geometric generic fibre
over an integral base. For the second, one can test the identities for
an extended morphism $\chi^*J\to I$ on a quasi-compact dense open over a
reduced base. This second test requires no flatness of the target $I$.
Existence of such an extension is a separate issue.
