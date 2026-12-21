# Heights and individual weighted orbits in a tame apartment

The integral in `Facet.Chart.integral` is the Lie algebra integral of
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §§4.7 and 5.2, with explicit choices of measures.
It uses a single rational orbit. The following coordinate conventions
allow the same metric to be used for several intermediate Levi groups
and over different local fields.

## Fixed directions

Fix the transport `t` of a subsystem `R` of a based datum `D`, and identify
an inner product space `V` with the real cocharacters by `e`. The condition
`t.Invariant e` requires the root reflections in `R` and their products,
and each lattice action of a tame operator, to act isometrically.
For the roots `S` of the Levi, `t.flat e S` imposes two linear conditions
on a real cocharacter. It vanishes on `S` and is fixed by every tame
operator. For `S ⊆ U ⊆ R`, `t.relative e S U` is
\[
  \mathfrak a_M^L=\mathfrak a_M\cap\mathfrak a_L^\perp,
\]
where the two flats correspond to `S` and `U`. This is the construction
of `relativeFlat` expressed using the character actions in `Transport`.
It works without choosing a common finite quotient for those actions.

`M.eval t e` evaluates the fixed central directions on rational characters
of `M.G`, restricted by `LeviHeight.restrict` in the chart coordinates.
Conjugating the torus by the chart element leaves these character values
unchanged. Given bijectivity, `M.project t e h U` inverts this evaluation
and applies orthogonal projection onto the relative space.

## Integral and measures

Use the rational parabolics of `L` with the given embedding `j` of `M`,
with Iwasawa decompositions relative to the model compact open subgroup.
For `z` in the Lie algebra of `M` put \(X=dj(z)\). The required containment
of its stabilizer in the image of `M` makes the translated vertex family
descend to the quotient. `LocalParabolics.vertices` projects the **negative**
Iwasawa heights in valuation units and subtracts the first vertex.
Translating all vertices by this common vector preserves the hull volume.
The integral is
\[
 |D^L(X)|^{1/2}\int_{L_X(F)\backslash L(F)}
   f(\operatorname{Ad}(g^{-1})X)\,
   \operatorname{vol}_{\mathfrak a_M^L}
   \operatorname{conv}\{-H_P(g)_{\mathfrak a_M^L}\}_P\,d\nu(g).
\]
The volume is the Euclidean volume on the relative space. `OrbitMeasure`
requires the quotient formula with `RationalLie.groupHaar` on `L(F)`
and a two-sided Haar measure on the actual stabilizer. The model compact
open in `L(F)` and the largest compact subgroup in the stabilizer have
mass one. In particular the same toral stabilizer normalization can be
used for all intermediate groups. Changing an ambient Haar normalization
scales its quotient integral by the same factor when the stabilizer
measure is held fixed.

The definitions take the ambient model, root indices, character
identification and quotient data as inputs. Applications specify that the
model compact is the one at the chosen special point, that the indices
describe the embedded groups, and that the point is regular semisimple.
These definitions alone do not assert convergence or comparison.
