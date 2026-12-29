# Realizing an adelic transfer at a common ordinary level

Arthur, *The Endoscopic Classification of Representations*, §3.2,
p. 134, uses a stable distribution evaluated on the transfer of a global
test in (3.2.3). `HeckeLinkRealizationStatement` addresses a change of
presentation in this evaluation. The ordinary spectral induction uses
tests at designated finite levels. Matching of Hecke tests is expressed
by equality of functions on regular points. The result gives sufficient
conditions for using the former on a pair satisfying the latter.

## Prescribed representatives

Fix an ordinary link `P` for a proper class between two sites. `Cofinal P`
requires every finite set of blocks containing the distinguished indices
to lie in a stage coming from a designated level. A source representative
`f` of `x` in the sense of `HeckeAuxiliaryRead.Represents` already comes
from some such level, with ordinary projection `x`. Let `g` be any
adelic transfer of `f`. For a target chart `B` compatible with the
component extension `C`, `common` finds a single level and a pair `a, b`
there such that

* the projections give `x` and `C.extend (B.read g)`,
* the inclusions into the two restricted tensor products give `f` and `g`
  themselves, and
* `IsTransferAt` holds on the places of the level.

The key step `above` chooses a finite representative of `g` and uses
`of_eq_iff` on **classes** in the stable restricted tensor product.
Equality of classes holds after adjoining units up to some finite stage.
Taking the local orbital classes commutes with this extension, by tensor
induction in `extend_class`. Transfer also commutes with extension by the
matching family inputs. Thus the two extended representatives match at
that stage and at every larger one. This argument needs no injectivity
of transition maps on classes. Cofinality and directedness now give a
level covering the stage and refining the original source level. Source
compatibility under refinement and `project_link` give the claimed
projections.

## Reading the regular orbital values

For a Hecke diagram `D`, site `i` and proper class `e`, `Readings D i e`
requires cofinality, a compatible target chart and a system of points in
the sense of `HeckeOrdinaryRows`. These points realize every finite
pattern of regular rows with target unit evaluations equal to one off
the chosen blocks. Each source Hecke test must have a representative of
its component extension whose source product gives the prescribed orbital
function. The target product must give the stable function of the chart
reading for every target tensor.

`Readings.realizes` chooses this source representative and uses chart
surjectivity for the given target test. Equality of the two orbital
functions gives adelic matching by `Points.matches_iff`. Applying `common`
provides the finite witnesses required by `D.Realizes i e`. The two claims
form `HeckeLinkRealizationStatement`. They leave construction of the
charts, product evaluations and regular points as hypotheses.
