# Restriction of a realized transport to a compatible subgroup chart: proof

Module `Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.SubsystemTransportStatement`
(module `Langlands.Endoscopy.Weighted.FacetSubsystem`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.subsystemTransportStatement`.

Write $K = F^{\mathrm{sep}}$ and $\Gamma = \operatorname{Gal}(K/F)$. Let
$C$ be a chart for the root set $R$ realizing a transport $t$
(`C.Realizes t`), and let $E$ be a chart for $S \subseteq R$ with a closed
embedding $j : E.G \to C.G$ compatible with $C$ (`C.Restricts E h j`). The
statement asks for a transport $s$ on $S$ that restricts $t$
(`t.Restricts s h`) and is realized by $E$ (`E.Realizes s`).

## The restricted table

`Chart.Restricts.subsystem` (module `Langlands.Endoscopy.Weighted.FacetInclusion`)
turns the compatibility of the two charts into the subsystem criterion
`C.Subsystem S j`. For that subsystem, `Chart.Subsystem.transport` (module
`Langlands.Endoscopy.Weighted.FacetSubsystemExpansion`) is the restriction of $t$
to $S$. It keeps the weight action of $t$, and its root permutations, shifts and
residues are those of $t$ on the included roots. Its permutations are
well-defined because `Chart.Subsystem.index_mem` shows that $S$ is stable under
each root permutation of $t$. That proof realizes the tame operator by an element
$\sigma\in\Gamma$, conjugates a root vector $E_a$, $a\in S$, and uses that the
image of the differential is Galois-stable and contains only the root lines in $S$.
`Chart.Subsystem.restricts` gives `t.Restricts s h`. The proof here takes this
$s$ and checks the four clauses of `E.Realizes s`.

## Auxiliary results

- `insertRoots_zero` and `insertRoots_single`: extension by zero sends the zero
  family to zero and the basis vector at $a\in S$ to the basis vector at the
  included root.
- `Chart.Restricts.comp_injective`: composition with $j$ is injective on
  geometric points, since a closed subgroup is a monomorphism
  (`IsClosedSubgroup.mono_overHom`).
- `Chart.Restricts.map_galois` and `Chart.Restricts.galois_comp`: the differential
  of $j$ (`Lie.targetMapLinear j K`) and composition with $j$ on geometric points
  commute with the action of $\Gamma$. These are `lieKernelHomLinear_map` and
  `LeviCoverIndexProof.conjugate_comp`.
- `Chart.Restricts.map_root`: $dj(E_a) = C_a$ for $a \in S$, where $E_a$ and $C_a$
  are the root vectors `E.root a` and `C.root a`. Both are the chart expansions of
  the basis vector (`Denominator.expand_symm_root`), and `Chart.Restricts.expand`
  with `insertRoots_single` compares them.
- `Chart.Restricts.exists_lift`: every geometric point $b$ of the torus of $E$ has a
  point $a$ of the torus of $C$ with $E.\mathrm{point}(b)\cdot j = C.\mathrm{point}(a)$
  and $\chi(b) = \chi(a)$ for all $\chi\in X$. Both torus character lattices are
  identified with $X$ by the charts, and the torus of $C$ is split over $K$. So
  `EquivariantCharacterValueDescent.exists_characterValue_eq` gives a point $a$ with
  the character values of $b$; additivity in the character is the private lemma
  `characterValue_add`. The torus clause of `Chart.Restricts` gives a point $b'$ of
  the torus of $E$ over $a$ with the same character values. By
  `EquivariantCharacterValueDescent.eq_of_characterValue_eq` the characters
  separate the points of the split torus of $E$, so $b' = b$.

## The realization `Chart.Restricts.realizes`

Fix a tame operator $\tau$ realized by $\sigma\in\Gamma$.

- **Torus.** For a point $b$ of the torus of $E$, take $a$ from `exists_lift`.
  The torus clause of `C.Realizes t` gives $a'$ with
  $\sigma\cdot C.\mathrm{point}(a) = C.\mathrm{point}(a')$ and
  $\sigma(\chi(a)) = (t.\mathrm{weight}\,\tau\,\chi)(a')$. The torus clause of
  `C.Restricts E h j` gives $b'$ over $a'$ with the character values of $a'$. Then
  $(\sigma\cdot E.\mathrm{point}(b))\cdot j = \sigma\cdot C.\mathrm{point}(a) =
  C.\mathrm{point}(a') = E.\mathrm{point}(b')\cdot j$. By `comp_injective` this
  gives $\sigma\cdot E.\mathrm{point}(b) = E.\mathrm{point}(b')$. The character
  identity follows by chaining the three equalities of character values.
- **Tangent.** Apply the injective differential
  (`Chart.Subsystem.injective`). By `map_galois`, `Chart.Restricts.expand` and
  `insertRoots_zero` the claim becomes the tangent clause of `C.Realizes t`.
- **Multipliers.** For $a\in S$ the multiplier clause of `C.Realizes t` at the
  included root gives $c$ in the graded piece at the shift with initial
  coefficient the residue and $\sigma C_a = c\,C_{t(\tau) a}$. The same $c$
  works for $E$: applying $dj$, by `map_galois`, `map_root` and linearity, both
  sides of $\sigma E_a = c\,E_{s(\tau)a}$ map to the two sides of the ambient
  identity, since the included root of $s(\tau)a$ is $t(\tau)a$. Injectivity of
  $dj$ concludes.
- **Tame fixedness.** If $\sigma$ fixes the tame field, then
  $dj(\sigma E_a) = \sigma C_a = C_a = dj(E_a)$ by the tame clause of
  `C.Realizes t`, and injectivity of $dj$ concludes.

The final theorem `subsystemTransportStatement` combines
`Chart.Subsystem.transport`, `Chart.Subsystem.restricts` and
`Chart.Restricts.realizes`. By `Transport.Restricts.unique` this restricted table is
the only transport on $S$ that restricts $t$.

## Origin

The statement is the transport part of the same-torus restriction in
`Langlands.Endoscopy.Weighted.FacetSubsystem`, derived from the split
filtration of Waldspurger, *Endoscopie et changement de caractéristique*, §2.3,
and the Levi and centralizer descent of *Changement de caractéristique pour les
intégrales orbitales pondérées*, §§4.1 and 6.1. In the root decomposition the
descent data permute the root lines and scale each line, as recorded by
`Chart.Realizes`. The closed subgroup contains exactly the root lines indexed by $S$.
Equivariance and injectivity of the inclusion and of its differential therefore
carry the descent data of the ambient chart to the subgroup chart.
