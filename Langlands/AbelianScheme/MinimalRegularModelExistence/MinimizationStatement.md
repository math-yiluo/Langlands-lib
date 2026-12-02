# Relative minimality from a supplied regular proper model

`Langlands.AbelianScheme.MinimalRegularModelOfRegularModelStatement`
assumes a regular proper model `(X, x, i)` of a smooth proper geometrically
connected curve `c` over the fraction field of a discrete valuation ring.
It asserts that there exists a relatively minimal regular proper model
`(Y, y, j)` and a morphism of models `f : X ⟶ Y`. The equalities
`f ≫ y = x` and `i ≫ f = j` make this a morphism over the base compatible
with the supplied identification of the generic fibre.

The assertion follows from *Semistable Reduction*, Lemma 8.5, by composing
the contractions of the exceptional curves. The terminal model has no
exceptional curve of the first kind. A further nonisomorphic morphism to
a regular proper model would give such a curve as the exceptional fibre
of its final blowup by *Resolution of Surfaces*, Lemma 17.1. Smoothness,
properness and geometric connectedness of `c` give the projective curve
with constant ring equal to its base field required in Lemma 8.5. See
`Langlands/AbelianScheme/MinimalRegularModel.md` for the comparison with the
Library's relative minimality predicate.

## Sources

- The Stacks Project, version ed88ff78, *Semistable Reduction*,
  `stacks-project-ed88ff78-semistable-reduction`, SHA-256
  `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
  Definition 8.4 and Lemma 8.5 (tags 0C2V and 0CD9, pp. 34–35).
  [Lemma 8.5](https://stacks.math.columbia.edu/tag/0CD9)
- The Stacks Project, version ed88ff78, *Resolution of Surfaces*,
  `stacks-project-ed88ff78-resolution-of-surfaces`, SHA-256
  `6c6efffce73e982fa6c090792042a1842e7f53816a18c24ea172749571fa3db7`.
  Lemma 17.1 (tag 0C5R, p. 52).
  [Lemma 17.1](https://stacks.math.columbia.edu/tag/0C5R)
