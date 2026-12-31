# Orbit comparisons for the Hecke formula

This module states two intermediate propositions for the proof of
`HeckeFormulaStatement` in `FacetHeckeFormula`. Both are internal formulations
of steps in the proof of Waldspurger 2009, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, Proposition 4.5,
pp. 1780–1782. Neither proposition is proved here.

## Geometry

`HeckeOrbitStatement` keeps all the field, rank, position, translation and
index hypotheses of `HeckeFormulaStatement`. Write `L` for the pointwise
fixer of the adapted alcove, `K` for the base integral subgroup, `A` for
the grade kernel at `v`, and `h` for the vector height of `J`. Then `L ≤ K`.
There are lifts `a, b', c` of `n₅, n₂⁻¹ n' n₁, n₁⁻¹` and a point `d` such that

* `m = d a y b' z c` with `y,z ∈ L`, and `h(d x) = flatHeight(l₄) + h(x)`.
* For each `i ∈ L` there is a `j ∈ L` with `h(i a x) = h(a j x)` for all `x`.
  Likewise there is a `j ∈ L` with `h(a i b' x) = h(a b' j x)` for all `x`.
  The choices of `j` can differ between the two assertions.
* `c A c⁻¹ ≤ L` and `L c ⊆ c A K`. In particular `L c K = c A K`.

The order of the factors follows from the first integral on p. 1781.
Inserting the two changes of alcove gives the middle motion `n₂⁻¹ n' n₁`,
the first motion after extracting the translation from `n n₂` is `n₅`, and
the last factor undoes `n₁`. This also specifies which subscripts to use
where later displays differ.

## Averaging

`HeckeFormulaReductionStatement` asserts that these comparisons together
with `IwahoriIndexStatement` and `BernsteinRealizationStatement` imply the
single-field formula. The intended comparison uses right `K`-invariance of
height. The last orbit is transitive under `c A c⁻¹` modulo `K`, so that
normalized averaging on `L c L` can be compared with averaging on `A`.
The two identities for `j` allow left factors from `L` to move into this
last average. The three double coset volumes account for the three parameters
of `Transport.formula`. The translation by `d` accounts for the monomial
multiplying its Bernstein coefficient.
