# Transfer of labels at a fixed set of places

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.3, p. 1208, use two relations for a relevant endoscopic datum.
The group denoted by $J$ here plays the role of the auxiliary extension
$M'_1$. Ellipticity and automorphy are unnecessary for the label comparison.

## Infinitesimal character

`InfinitesimalRestriction` takes as input the two central maps for the datum.
Write $Z_G$ and $Z_J$ for the centers of the complexified enveloping algebras
at infinity, exactly the domains of `CanonicalInfinitesimalCharacter`.
The intended maps are the specialization $s:Z_J\twoheadrightarrow Q$ at the
auxiliary torus character and the restriction $r:Z_G\to Q$ of Harish-Chandra
polynomials along the parameter map. `Related` means that some character
$\psi$ of $Q$ has $\nu'=\psi\circ s$ and $\nu=\psi\circ r$. This records
central eigenvalues in the two actions on a stable packet and its transfer.
The surjection permits auxiliary character constraints. It can be the identity
in their absence. Only the algebra maps and surjectivity are encoded here.
Their construction from the datum and compatibility with transfer are external
inputs to this description.

## Outside character

The finite set $V$ records the finite places only. `AdelicLevels.Realizes`
compares a character of the full outside Hecke algebra with a Satake family.
It requires the same local levels, equality at each single-place double coset
as in `HeckeJoint.satake`, and the corresponding product on arbitrary double
cosets. The product uses `finprod`. The components of each adele belong to
the level almost everywhere by `AdelicLevels.eventual`, and bi-invariance
and the value at $1$ give factor $1$ at these places outside $V$.

`MatchesOutside` uses the local auxiliary embeddings of `HeckeTransfer`.
For **each** $v\notin V$ one lift of Frobenius in the endoscopic subgroup
must give both classes, by the embedding for $J$ and by inclusion for $G$.
`SphericalTransfer` asks for such matching realizations of the two Hecke
characters. All bad places must be in $V$. The almost-everywhere quotient
used in the global distribution comparison forgets information needed here.
No assumption of compatibility with a global central character is imposed
on either individual family. Satake realizations and the embeddings attached
to the datum are inputs. Neither relation asserts injectivity or surjectivity
of transfer.
