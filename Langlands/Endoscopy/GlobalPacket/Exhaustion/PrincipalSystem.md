# Adding the principal term to the class identity

`PrincipalSystemStatement` is the Hecke coefficient calculation needed to
apply the separated comparison to an ordinary quasi-split group. The target
discrete decompositions are Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5), and
Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8).
The calculation is internal to the Hecke comparison. It uses the same
separation of self and proper data as `HeckeDiagram.Principal.system`,
with a single self index of weight one. For an application the self class
must have this normalization.

Let $P$ be a principal matching at a Hecke stage over a number field and
$B$ any admissible system, intended for the proper endoscopic terms.
`P.system B` adjoins one always active self summand. It preserves all
original transfer maps, coefficients and active sets on the other indices.
`P.rows` adjoins the given stable coefficient family $A$ to the families
$C$ of the original system. `P.extend` adjoins an ambient test to a family
of transferred tests.

The enlarged system is admissible. A family matches a level test under $B$
exactly when extending it by that same test gives a match under the enlarged
system. For any grouping map to a small type, any ambient coefficients $I$
and any $A$ stable under equality of stable orbital evaluations, the full
class identity for $I$ is equivalent to the original class identity for
$I-A$. This is an equivalence on all matching tests. For arbitrary tests
the weighted sum on the extended family equals the component of $A$ plus
the old weighted sum, with the same grouping map, label and level.

The identities follow by splitting the finite sum and using identity
transfer on the self summand. Stability permits replacing its matching
representative by the level test. The subtraction $I-A$ refers to the
proper **endoscopic** expansion. The proper Levi trace on the spectral
side remains an independent term in `OccurrenceModel.SliceIdentity`.
