# Fppf descent for the classifying pseudofunctor of an affine group scheme

`Langlands.GroupScheme.FppfTorsor.classifyingStackStatement` proves
`ClassifyingStackStatement` from `Langlands.GroupScheme.TorsorPseudofunctor`.
For every scheme $S$ and every group scheme $G$ affine over $S$, the
pseudofunctor `classifying G` is a stack for `Scheme.fppfTopology.over S`.
The site includes all schemes over $S$. The argument imposes no smoothness
or finite presentation condition on $G$.

## Descent of arrows

The proof uses the two fields of Mathlib's `Pseudofunctor.IsStack`. The
prestack field is `classifying_isPrestack` from `TorsorClassifyingPrestack`.
An arrow of canonical descent data acts on points of the source torsor over
the covering sieve. These values glue by subcanonicity on the total scheme
of the source. Evaluating at the universal point on each restriction recovers
the given arrows, and separatedness gives uniqueness.

## Descent of objects

For a covering sieve $R$ on $X$ in `Over S`, use all its arrows as the
family $f$. The identities `Sieve.ofArrows_category` and
`Sieve.overEquiv_ofArrows` show that the underlying scheme arrows generate
an fppf covering sieve on the scheme of $X$. Given any descent datum for
$f$, the proof applies the following constructions in the modules under
`Langlands.GroupScheme.TorsorClassifyingStack`.

1. `Points` interprets the descent maps as transport of points along
   different factorizations of a test map. It verifies restriction using
   the composition comparisons of `classifying G`.
2. `Families` constructs the sheaf of compatible points. On every test
   scheme factoring through a cover member it is locally represented by
   the indicated pullback torsor. Affineness of $G$ gives affine structure
   maps for these models. `Models` obtains a global representation by
   finite affine refinement over affine opens and Zariski gluing, and
   descends the fppf and surjectivity properties.
3. `Action` glues the unique local group elements relating any two
   sections. This gives a simply transitive presheaf action, hence a
   scheme torsor representing the sheaf by `Stack.solution_nonempty`.
4. `Local` constructs the local equivariant isomorphisms by evaluation.
   `Compatibility` proves that they respect the original transitions on
   all overlaps. In particular `Stack.Solution.iso` identifies the image
   of the global torsor under `toDescentData` with the given datum.

This supplies essential surjectivity for every covering sieve, the second
field of `IsStack`.
