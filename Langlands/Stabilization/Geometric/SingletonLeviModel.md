# Arithmetic rows at one additional finite place

Let $V$ be a finite set of places and $q$ a finite place outside $V$.
This is the singleton case of the comparison in `MWAddedPlaces`,
for use with the unipotent return. It keeps the specified Levi, the
classes and the map to the datum when forming the local model. The
mathematical inputs are those of Arthur, *A stable trace formula I*,
§5, pp. 68–69 and §8, pp. 104–107.

## The place and the local inputs

The splitting model of `AddedModel` has a bijection `site` with the
finite places in $(V\cup\{q\})\setminus V$. The subtype has the single
element `newPlace`. Its preimage `point` maps to $q$ under `embedding`,
and `singleton` computes the model's `addedSet`.

`PlaceRows.inputs` uses the image of the given regular indices for
the germ reduction. These indices come from admissible tori of the
transfer setup, with strong regularity required in both the Levi and
the ambient group. The unramified input is the generalized fundamental
lemma at those indices. For a ramified datum the hypotheses are zero
endoscopic expression, a permutation of classes preserving the weighted
integral, and the nontrivial scalar action on transfer factors at the
regular indices. The range description lets the proof use each of the
germ, fundamental lemma and symmetry hypotheses at its stated indices.

`singleInputs` transports the weighted input at `newPlace` to each
model place by uniqueness. `singletonModel` uses the resulting inputs
together with the two splitting laws, the surjection to datum classes
and the identifications of both expressions supplied by `AddedModel`.
It constructs the local model on the original splitting data.

The weighted input `FundamentalAt` must be available at the chosen
place. `almost_outside` permits simultaneous avoidance of $V$ and a
fixed finite exceptional set, for example the exceptional places of
the weighted fundamental lemma. Use at an exceptional place would
require the weighted input there as well. This construction makes no
extension of the range of Assumption 5.2 or Lemma 5.3 of STF I.

## Application to the two kinds of rows

When the datum ramifies at $q$, `omittedIntegral` gives the ramified
row of an omitted product. The unramified implication holds by
contradiction. The class bijection and equality of transfer factors
and weighted integrals identify the transferred sum with the indicated
source row by `StableLevel.ramifiedIntegral`.

At the trivial datum, `ordinary` constructs `OrdinaryRow` for
`StableFlagIntegrals`. It uses the given class mapping to the trivial
datum label. The class bijection preserving factors and orbital
integrals restricts to the finite supports by `StableLevel.classReindex`.
Both applications require the indicated arithmetic settings, models
and comparisons of individual classes with the level under study.
