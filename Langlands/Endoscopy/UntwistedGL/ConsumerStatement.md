# Transport to parabolic models

`ConsumerStatement` gives the two uses of the untwisted GL identity in
[AGIKMS, §§6.2 and 6.5, pp. 104–105 and 113–114](https://arxiv.org/abs/2410.13504v3).
It is conditional on `EqualExponentStatement`, `CoTemperedRowsStatement`
and identifications of the given operators with the analytic models.

## Comparing the operators

`Compares` uses two linear equivalences between section spaces. The first
identifies the source with the original block induction, and the second
identifies the Weyl-translated space with the induction of the named
primed blocks. For each normalized value $R$ the two equations are

$$
t\,\mathrm{op.normalized}=R\,s,\qquad
s\,I_P(\mathrm{op.extension})=I_P(e)\,t .
$$

Here $s,t$ denote the equivalences. `extendLevi` is the map on sections
induced by the given extension in `ParabolicModel.Operator.selfMap`.
The two comparisons do not prescribe a scalar for the composite.
`BlockIdentity` supplies both existence of $R$ and the equation
$I_P(e)R=1$. Allowing the section spaces to be in different universes
keeps the comparison applicable to the abstract parabolic models.

## The two specializations

* `EqualModel` specifies irreducible tempered factors with one common
  complex shift and a normalized tensor identification. In the sorted
  model of §6.5 the conclusion for every piece of the decomposition
  is exactly the argument required by `Decomposition.stages`.
* `RowModel` specifies strict tempered rows, unitary reversal images and
  the descent of the identifications normalized on the sorted tempered
  tensor. In §6.2 `mergedModel` uses the very parabolic, Levi projection,
  half modulus and section space of `Presentation.Merged`. The
  presentation numbers factors starting at the inside, so `outsideFirst`
  conjugates the given permutation by the decreasing equivalence
  `Merged.order`. When the linear maps of `Presentation.Permutations`
  are the self-maps of these operators, the conclusion gives both their
  intertwining-map identities and `Permutations.Normalized`.

The comparison does not construct a descent from the classical group,
or imply that an arbitrary abstract parabolic model carries the stated
normalizations. The two separate equations and the description of the
Levi identification are the model hypotheses.
