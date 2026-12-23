# Conjugated full fixers and normalizer representatives of parabolic cells

The module has two parts. The first proves that conjugating a compact
realization, or a full fixer, by a graded motion gives a compact
realization, or a full fixer, at the target position. The second is
`Facet.NormalizerCellsStatement`. It describes parabolic double cosets
\(Q(F)\backslash G(F)/G_v\) by integral normalizer representatives that
induce the same target positions and grade maps in two fields. It
follows Waldspurger, *Endoscopie et changement de caractéristique :
intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009), Lemma 3.11
(p. 1775), with the map \(n\mapsto n_F\) of §3.9 (pp. 1773–1774). The
module states `Facet.NormalizerCellsStatement` and does not prove it.

## Conjugate subgroups

For a subgroup \(K\) of a group \(\Gamma\) and \(n\in\Gamma\),
`conjugateSubgroup K n` is \(nKn^{-1}\). It is described by the
condition \(n^{-1}gn\in K\) (`mem_conjugateSubgroup`).
`conjugateHom K n` is the homomorphism \(g\mapsto n^{-1}gn\) from
\(nKn^{-1}\) to \(K\), and it is surjective
(`conjugateHom_surjective`). The identity
\(n\,(n^{-1}gn)\,(n^{-1}z)=gz\) for an action is `conjugate_smul`.

For a homomorphism \(\varphi\) on \(K\), `conjugate_ker_map` identifies
the kernel of \(\varphi\circ\) `conjugateHom K n`, viewed in \(\Gamma\),
with the preimage of the kernel of \(\varphi\) under
\(g\mapsto n^{-1}gn\). In a topological group this map is continuous
(`continuous_conjugate`). Hence openness of \(K\) and of the kernel
passes to the conjugate (`isOpen_conjugateSubgroup`,
`isOpen_conjugate_ker_map`). Compactness passes to the conjugate
because \(nKn^{-1}\) is the preimage of \(K\) under a homeomorphism
(`isCompact_conjugateSubgroup`).

## Transported residual actions

For a residual action `Z : Residual t v` and additive isomorphisms
\(\tau_d\) from the grades at \(v\) to the grades at \(w'\),
`Residual.transport Z τ` keeps the finite group of `Z`. It acts at
depth \(d\) by \(h\cdot y=\tau_d(h\cdot\tau_d^{-1}y)\)
(`Residual.transportAction`, `Residual.transport_smul`).

## Graded motions

`Chart.GradedMotion f v w' n τ` says that \(n\) carries the position
\(v\) to \(w'\), carries each lattice at \(v\) onto the lattice at
\(w'\) of the same depth, and acts on leading coefficients through
\(\tau\). Two consequences are proved:

- `Chart.GradedMotion.reduce_eq`: the reduction of \(nX\) at \(w'\) is
  \(\tau_d\) applied to the reduction of \(X\) at \(v\);
- `Chart.GradedMotion.range_eq`: if the leading coefficients at \(v\)
  fill the grade at depth \(d\), then those at \(w'\) fill the grade
  at \(w'\). Every element at \(w'\) is \(nX\) for a lattice element
  \(X\) at \(v\).

## Conjugated compacts and full fixers

`Compact.conjugate U h`, for a compact realization `U : Compact f M` and a
graded motion `h`, is a compact realization for `M.transport τ`. Its group
is \(nK_Un^{-1}\), and its reduction is the reduction of `U` composed
with `conjugateHom`. The lattices at \(w'\) are stable because
\(gX=n\,(n^{-1}gn)\,(n^{-1}X)\) (`Compact.conjugate_stable`).
Equivariance of the reduction follows from `reduce_eq` applied to
\(n^{-1}X\) and to \((n^{-1}gn)(n^{-1}X)\)
(`Compact.conjugate_equivariant`). Openness, compactness and the open
kernel come from the previous section. The range condition comes from
`range_eq`. Membership is \(g\in nK_Un^{-1}\iff n^{-1}gn\in K_U\)
(`Compact.mem_conjugate`).

`Inherited.At.conjugate U h` conjugates a full fixer `U : Y.At Z` of
\(v\). The result is a full fixer of \(w'\) for the transported residual
action. Since `h.carries` says that \(n\) carries \(v\) to \(w'\),
composing it with its inverse (`Chart.carries_self_iff`) shows that
\(n^{-1}gn\) fixes \(v\) exactly when \(g\) fixes \(w'\).

`Inherited.At.Inclusion.conjugate i h h₀` conjugates an inclusion
`i : U.Inclusion U₀` into the full fixer of an enclosing chart. It uses
a graded motion `h` by \(n\) and a graded motion `h₀` by the image of
\(n\) under `i.j`. The result is an inclusion of the conjugated
compacts through the same morphism `i.j`. Membership is preserved
because `i.j` is a homomorphism on points.

## Cell targets

`CellTarget t t₀ v` holds the data of a `CellMotion` other than the
residual actions. These are a target position \(w\) satisfying both
position conditions, preservation of admissibility at unchanged depth,
and grade isomorphisms `move` and `outerMove` in the two transports.
`CellTarget.motion c Z Z₀` adds the transported residual actions
`Z.transport c.move` and `Z₀.transport c.outerMove`.

`CellTarget.Realizes i c n` says three things about
\(n\in G(F)\). It is integral, i.e. lies in the special base compact
`Y.base.model.integralPoints`. It is a graded motion from \(v\) to the
target with grade maps `c.move`. Its image under `i.j` is a graded
motion in the enclosing chart with grade maps `c.outerMove`. From such
an \(n\), `CellTarget.representative` builds an
`Inherited.Representative` for `c.motion Z Z₀`. Its compacts are the
conjugates `U.conjugate` and `U₀.conjugate`, and its inclusion is
`Inclusion.conjugate`. Its point is \(n\) (`CellTarget.representative_n`).

## The statement

`Facet.NormalizerCellsStatement` has the hypotheses of
`Facet.DoubleCosetsStatement`. These are two nonarchimedean local fields
\(F\), \(F'\) with the same finite residue field \(k\), the good
characteristic bound, invariant Euclidean frames, the position
conditions for \(v_0\) and \(v\) in both transports, inherited
realizations in both fields with their enclosing realizations,
parabolics `J`, `J'` with the same root sets, full fixers `U`, `U'` of
\(v\) for the same residual action `Z`, and inclusions `i`, `i'`. The
conclusion gives a number \(b\), cell targets
\(c_1,\dots,c_b\), and points \(n_j\in G(F)\), \(n'_j\in G(F')\) such
that:

- \(n_j\) realizes \(c_j\) through `i`, and \(n'_j\) realizes \(c_j\)
  through `i'`;
- every \(g\in G(F)\) lies in `J.cell U (n j)`, that is in
  \(Q(F)\,n_j\,G_v\), for exactly one \(j\);
- every \(g\in G(F')\) lies in \(Q(F')\,n'_j\,G'_v\) for exactly one
  \(j\).

## Relation to the source

Waldspurger fixes in §3.9 a map \(n\mapsto n_F\) from the reduced
normalizer \(N^d_{\mathrm{red}}\) to the normalizer \(N_{d,F}\) of the
torus in \(G_d\), for every field \(F\) of the class \(CL_q\). This map is
compatible with the actions on the apartment. For \(v'=n_R(v)\) it gives
\(\mathrm{Ad}(n_F)(G_{d,v})=G_{d,v'}\). By diagram 3.9(4), the induced
map of reductive quotients is \(\mathrm{Ad}\circ\pi_N(n)\), which does
not depend on \(F\). By p. 1775, \(n\in N^d_{\mathrm{red},v_d}\) if and
only if \(n_F\in K_d\), the special compact. Lemma 3.11 takes a set
\(M\subset N^{d,0}_{\mathrm{red},v_d}\) of representatives of
\(N^{L,d}_{\mathrm{red}}\backslash N^d_{\mathrm{red}}/N^d_{\mathrm{red},v}\).
It states that for every \(F\in CL_q\) the map
\(n\mapsto Q_d\,n_F\,G_{d,v}\) is a bijection from \(M\) onto
\(Q_d\backslash G_d/G_{d,v}\).

The statement keeps the consequences used in §5.3. The common index set
is the finite set \(M\). The representatives \(n_F\) and \(n_{F'}\) are
integral. They move \(v\) to the same target \(n_R(v)\) and induce the
same maps on the graded pieces. These are the field-independent maps
of diagram 3.9(4) and of its Lie analogue relating
\(\pi^L_{d,v,r}\) and \(\pi^L_{d,v',r}\), which is used for 5.3(4). The
double cosets are disjoint and cover \(G(F)\). The statement does not
name the reduced normalizer or the map \(n\mapsto n_F\). The enclosing
chart condition corresponds to §5.3, where the representatives lie in
the Levi \(L_d\) and act on both \(L_d\) and \(G_d\).

Together with `Facet.ProjectionStatement` (module `FacetLeviProjection`)
for both fields, the statement implies `Facet.DoubleCosetsStatement`.
Take the cell motions `(c j).motion Z Z₀` and the representatives
`(c j).representative`. The cells condition is the covering given
here. The projection conditions are instances of
`Facet.ProjectionStatement` at \(v\) and at the target positions.
Conversely, the cell part of `Facet.DoubleCosetsStatement` gives this
statement. Keep the target and grade maps of each cell motion and the
point of each representative. The fields `integral`, `graded` and
`outerGraded` of `Inherited.Representative` are the three conditions
of `CellTarget.Realizes`.
