# Projecting the archimedean block

Let $D$ be the restricted product cocycle datum for the adelic tame linear
levels of rank $r$ over a number field $K$. The group $B$ here is the
product of its local covers indexed by the archimedean subset of all
places. `kpArchBlockProjection` reindexes this product by infinite places,
assembles it into the pure archimedean subgroup of the adelic cover, and
projects to $M=\mathrm{GL}_r(K_\infty)$.

For a finite coefficient group, topological local groups with local
projections that are local homeomorphisms, and lifted levels open almost
everywhere in the cofinite sense, `kpArchBlockProjection_spec` proves that
this homomorphism is proper and onto. With Borel measurable structures,
the image of any Haar measure on $B$ is therefore a Haar measure on $M$.
This follows by composing the reindexing homeomorphism, the proper
surjection `kpArchAssembly` and the finite central cover
`kpPureArchimedeanProjection`, then applying the pushforward theorem for
Haar measures using compact preimages.

The link with block integration comes from `kpSecondBlock_eq_archAssembly`.
With the archimedean subset finite, the second block homomorphism agrees
with assembly followed by inclusion. The proof checks that both use the
identity at finite places and the given coordinate at each infinite place.
Thus its adelic projection is the infinite inclusion of the projected
block. For any homomorphism $j$ lifting the infinite inclusion and any
$y\in B$, `kpSecondBlock_eq_coefficient` gives a coefficient $z$ such that

$$
 D.\mathrm{kpSecondBlock}(y)=\mathrm{inl}(z)\,j(\mathrm{kpArchBlockProjection}(D,y)).
$$

Indeed the quotient of the two lifts lies in the projection kernel.
