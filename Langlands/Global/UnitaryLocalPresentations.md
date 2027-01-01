# Local fields for the unitary comparison

`Langlands.Global.UnitaryMatrixModel.LocalPresentationsStatement`
states the quadratic case of the decomposition of a separable extension
at a place, with explicit maps for the unitary matrix model. The module
does not prove the statement.

Fix a quadratic extension of number fields \(L/K\) by giving a basis
\(\beta\) indexed by `Fin 2`, and take a nonidentity \(K\)-automorphism
\(\sigma\) of \(L\). For a place \(i\) of \(K\), `Fibre L i` is
`FinitePlacesAbove L v` or `InfinitePlacesAbove L v` according to the
kind of place. Write \(w\) also for `upstairs i w`, the corresponding
place of \(L\). For every bicontinuous ring isomorphism
\(e_F:F\to K_i\) of the kind specified below, one of the following holds.

* `HasSplitPair` supplies `IsSplitAt` for two distinct places \(w,w'\)
  exhausting the fibre, with bicontinuous ring isomorphisms from
  \(F\) to \(L_w,L_{w'}\). Let \(j,j'\) be the resulting embeddings of
  \(L\) into \(F\) via the inverse maps, written `baseMap` in Lean.
  Then \(j\) extends the chosen embedding of \(K\) and \(j'=j\circ\sigma\).
  In particular \(j\) selects a projection of the split quadratic algebra.
* `IsFieldAt` gives a unique place \(w\), a bicontinuous ring
  isomorphism \(e_E:E\to L_w\), a basis \(B\) of \(E/F\) indexed by
  `Fin 2` and an \(F\)-automorphism \(\tau\). The resulting map
  \(j:L\to E\) satisfies `IsFieldPresentation` with these choices.
  It restricts to the specified embedding on \(K\), sends \(\beta\)
  to \(B\) and intertwines \(\sigma\) with \(\tau\). In particular
  \(\tau\) is nonidentity by injectivity of \(j\).

At a finite place, \(F\) ranges over `PadicField p` with its canonical
topology, for every prime \(p\). The quadratic field in the second case
is another `PadicField p` in a scalar tower over \(\mathbf Q_p\), with
`QuasiSplitUnitary.conjugation` for \(\tau\). This gives the data for
`finitePointsHomeomorph`. At infinity, \(F\) ranges over topological
rings that are fields. In the field case \(E\) is a separable extension
with the module topology and is a topological ring, as needed by
`pointsHomeomorph`. The continuity hypotheses on the base identification
are part of the statement in both cases.

## Derivation

See Neukirch, *Algebraic Number Theory* (1999), Chapter II, §8,
Propositions (8.2)–(8.3) and Corollary (8.4), pp. 163–164.
The isomorphism
\[
L\otimes_K K_i \longrightarrow \prod_{w\mid i} L_w
\]
sends \(a\otimes b\) to the products of the natural images of \(a,b\).
The sum of the local degrees is two. With two factors each has degree
one, and the maps on \(L\) are the two distinct embeddings given by
the roots of a quadratic polynomial. With one factor the images of
\(\beta\) give a basis and \(\sigma\otimes 1\) induces the nontrivial
automorphism. These identifications respect the completion topologies
by uniqueness of the finite dimensional vector space topology over a
local field. Transport the base scalar action through \(e_F\).

At a finite place equip \(L_w\) with the composite scalar action
of \(\mathbf Q_p\) through \(F\). This gives a finite extension by
transitivity and a scalar tower by construction. Its completion topology
is the module topology over \(\mathbf Q_p\) by finite dimensionality
and continuity of the action, hence agrees with the canonical topology.
The same topology argument for a base completion appears in
`CompletionPadic.completion_topology_eq`. The unique nonidentity
automorphism agrees with `QuasiSplitUnitary.conjugation` by
`QuasiSplitUnitary.existsUnique_conjugation`. This reasoning uses
separability in characteristic zero and allows ramification and \(p=2\).
