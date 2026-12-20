# Norms on a split overlap and the marked cocharacter formula

This module isolates the marked-point calculation in the proof of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73, using the induced torus method of *Fibration de Hitchin et
endoscopie*, Lemma 6.6, pp. 30–32. The chart conditions and the refinement
of a marked square are auxiliary formulations for this calculation.

`UnitRestriction.IsNormChart` describes a homomorphism from a power of
the restriction of units. In the character chart on the overlap, its value
at a character $\chi$ is the product over $h\in\Gamma$ and coordinates $i$
of the unit in coordinate $i$ evaluated on sheet $h$, raised to
$\langle\chi,\rho(h)b_i\rangle$. `NormSheets` requires sections over the
overlap, an open sheet over the étale neighbourhood restricting to the
identity sheet, and disjointness of the other sheets from that sheet.
The product identity is a hypothesis for every section of the power.

`IsNormChart.column` tests a cocharacter column on a unit equal to $u$ on
the identity sheet and one off that sheet. Only the identity factor
contributes. Summing the pairings against the basis expansion of $n$
gives $u^{\langle\chi,n\rangle}$. `NormSheets.transitions` applies
`MarkedModification.exists_pointParameter` to obtain one point parameter
that works for every $n$.

`MarkedModification.Refinement` permits changing the marked square by
compatible maps of its pieces and overlap preserving the parameter there.
The trivializations of a modification restrict along these maps. By
naturality of the regular torus chart the restricted transition has the
same cocharacter in `FramedModification.refined_values`.

`HasMarkedNorm` asks for such sheets and the product formula after a
refinement of each framed square. For a finite flat, locally finitely
presented cover by a smooth proper integral curve over an algebraically
closed field, `HasMarkedNorm.computes` uses this condition and right
exactness of the induced difference presentation on components. It applies
`UnitRestriction.class_projection` to the restricted modification and
identifies its class with the projection of $n$ to coinvariants transported
by the inverse component equivalence. Existence of the geometric norm,
the charts and the right exact sequence are separate inputs.
