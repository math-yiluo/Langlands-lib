# The dilation action on the split regular centralizer

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3, p. 31,
uses the multiplicative group action on the regular centralizer $J$ over
the characteristic base. `RegularCentralizerDilationStatement` treats a
split pinned group over a field in good characteristic, with the chosen
characteristic map and Kostant section.

There is a unique comparison $f:\chi^*J\to I$ extending the regular
conjugation formula and admitting a unique compatible dilation on $J$.
Compatibility means that the action covers the base dilation and acts by
group homomorphisms between fibres. For a Lie element $x$, a point $j$ of
$J$ over $\chi(x)$ and a unit $t$, the images of $(x,j)$ and $(tx,tj)$
under the comparison have equal group components. These requirements
are imposed on arbitrary test schemes by `IsSectionScaling`. No dilation
invariance of the Kostant section is part of the hypotheses.
