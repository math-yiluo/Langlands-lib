# Ordinary Lie unit transfer outside a finite set of places

`OrdinaryAuxiliaryUnitStatement` deduces `OrdinaryAuxiliaryUnits` from
[`LieTrace.OrdinaryUnitStatement`](../LieTrace/OrdinaryUnit.md).
For each number field \(k\), finite place \(v_0\), finite set of bad places
\(B\), rank bound \(n\) and threshold \(L\), one finite set \(S\) contains
\(B\cup\{v_0\}\) and works simultaneously at all finite places \(v\notin S\).
There the residue characteristic exceeds \(L\), and `OrdinaryUnitsAt`
holds on the actual completion \(k_v\) for the bound \(n\). In particular
no residue characteristic or unramifiedness condition is imposed at
\(v_0\).

The set is chosen before any auxiliary data. `OrdinaryUnitsAt` uses the
quasi-split group as its own inner form with identity twist and trivial
cocycle. It requires `PinnedDuality`, `OrdinaryGeometry` and absolute rank
at most \(n\). Both integral models are reductive, each ambient Haar
measure gives the corresponding hyperspecial group mass one, and the
torus measures correspond at every image pair. The factor equals one
at image pairs where the ambient element is integral with unit
discriminant. For the two hyperspecial Lie lattice indicators the
conclusion is `OrdinaryMatches` on every row, including existence of
finite orbit presentations and the equality for every such presentation.
No ellipticity condition is used for these auxiliary data.

The quantification over places comes from Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §10.4 (lf) and §10.5 (1),
p. 216. In §7.5, p. 195, the identity permits a nonzero constant
independent of the regular parameter. Here the normalization of
Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales* (2006 manuscript), §1.6, p. 12, §§4.7 and 4.9, pp. 51–52,
gives constant one. The discriminant factors are included in the
orbital integrals. The arithmetic implication leaves the construction
of these good integral models and normalized factors separate.
