# From the ordinary rows to distributions

The theorem `invariantGeneration` proves `InvariantGenerationStatement`
of the module `Langlands.Stabilization.Geometric.InvariantGeneration`.

The proof first fixes an enlargement and a semisimple part. If $\mu$ is
outside the elliptic set at $V$, the preimage condition in
`EllipticInputs` excludes every $\mu\otimes k$ from the elliptic set at
$S$, so every summand in the ordinary row is zero (`row_mem`). This
applies also to the full group, whose row is the one of the unramified
unit (`full_mem`). Consequently the right side of (2.8) vanishes outside
the ordinary domain `OrbitalLevis.Γ`, by the definition of that domain
using the nonzero coordinates `resΓ` of induction (`off_domain`).

For a proper Levi, if a weighted projected vector `induced` is nonzero,
its source $\mu$ must be elliptic and the projection of $\mu^G$ to the
part $p$ must be nonzero. Some coordinate $j$ of the latter is nonzero,
by injectivity of the basis representation. Then $\langle p,j\rangle$
lies in the ordinary domain and the restriction of this index has $\mu$
in its support. Thus the possible sources lie in a finite union, over the
finitely many ordinary indices in $p$, of the restriction supports, which
are finite by `RestrictionLaws` (`finite_induced`). The full-group row on
$p$ is supported directly on the ordinary domain. This proves the two
finiteness assertions.

The nonzero terms of `block` are now scalar multiples of ordinary
generators, so the finite sums lie in their span (`block_mem`). Applying
the coordinate linear map of the basis to the finite sums recovers the
full-group coefficient from the single matching basis element, and the
proper coefficients `properRow` by the definition of `resΓ` as a
coordinate of induction (`block_coord`). This proves the coordinate
identity and membership in the span; `fixed` collects the four
conclusions at one enlargement.

Finally apply the assumed (2.8), `InvariantFormula`, for one $\gamma$ at
a time and one sufficiently large $S\supseteq V$ to deduce that $a^G$ is
supported on the ordinary domain. For fixed $p$, intersect the eventual
conditions for the finitely many ordinary indices in that part and the
eventual elliptic inputs. Every other coordinate vanishes on both sides,
by this support and by `off_domain`. Injectivity of the basis
representation gives the simultaneous identity
`invariantBlocks orbital p = block` at every such $S$, and choosing one
$S$ containing $V$ gives `InvariantGenerated`. The argument uses no
comparison on smaller groups.
