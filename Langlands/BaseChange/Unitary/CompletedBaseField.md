# The base field inside the completed maximal unramified extension

Let \(F\) be a nonarchimedean local field of characteristic zero, \(\breve{\mathcal O}\)
the completed maximal unramified integers `Integers F`, \(\breve F\) its fraction
field and \(\mathrm{Fr}\) arithmetic Frobenius on \(\breve F\)
(`fractionArithmeticFrobenius F`). The canonical map
\(\mathcal O_F\to\breve{\mathcal O}\subset\breve F\) (`completedBaseIntegerMap F`)
extends uniquely to a field homomorphism \(F\to\breve F\), whose image is fixed by
\(\mathrm{Fr}\). This file fixes that homomorphism, so that \(\breve F\) can be
treated as an \(F\)-algebra in the comparison of algebras over \(F\) with their
coordinates over \(\breve F\), as in R. E. Kottwitz, *Base change for unit elements
of Hecke algebras*, Compositio Math. 60 (1986), §1, printed pp. 240–244
(`kottwitz-1986-base-change-unit-elements`).

## Statements

- `exists_completedBaseFieldMap`: there is a ring homomorphism
  \(f:F\to\breve F\) with \(f(x)=\) `completedBaseIntegerMap F x` for every integer
  \(x\) of \(F\) (`baseIntegers F`) and \(\mathrm{Fr}(f(x))=f(x)\) for every
  \(x\in F\).
- `completedBaseFieldMap F`: a homomorphism chosen as in
  `exists_completedBaseFieldMap`.
- `completedBaseFieldMap_baseIntegers`: on integers of \(F\) it is
  `completedBaseIntegerMap F`.
- `fractionArithmeticFrobenius_completedBaseFieldMap` and
  `fractionArithmeticFrobenius_pow_completedBaseFieldMap`: its values are fixed by
  \(\mathrm{Fr}\) and by every power \(\mathrm{Fr}^m\), \(m\in\mathbb N\).
- `eq_completedBaseFieldMap`: every ring homomorphism \(F\to\breve F\) that agrees
  with `completedBaseIntegerMap F` on the integers of \(F\) equals
  `completedBaseFieldMap F`.
- `FrobeniusFieldEmbedding.fieldMap_algebraMap`: if \(B\) is an \(F\)-algebra and
  \(T\) is a `FrobeniusFieldEmbedding F B m c` whose field map, composed with
  \(F\to B\), agrees with `completedBaseIntegerMap F` on the integers of \(F\), then
  the field map of \(T\) composed with \(F\to B\) is `completedBaseFieldMap F`.
- `isEmbedding_completedBaseFieldMap`: when \(\breve{\mathcal O}\) is a discrete
  valuation ring, `completedBaseFieldMap F` is a topological embedding of \(F\) into
  \(\breve F\) with the topology of its discrete valuation
  (`frobeniusCompletionTopology F`).

## Proofs

`exists_completedBaseFieldMap` applies `exists_linearFrobeniusFieldEmbedding` of
`Langlands.BaseChange.Unitary.FrobeniusLinearEmbedding` to \(B=F\), of degree
\(m=1\), with the identity structure map. It gives an \(F\)-algebra automorphism
\(c\) of \(F\) and a Frobenius field embedding \(T\) whose field map is the canonical
map on integers. Since \(T\) intertwines \(c\) with \(\mathrm{Fr}\) and \(c\) fixes
the image of \(F\) in itself (it is \(F\)-linear), \(\mathrm{Fr}\) fixes every value
of the field map.

The properties of `completedBaseFieldMap F` are the two clauses of the chosen
witness, and the statement for \(\mathrm{Fr}^m\) follows by induction on \(m\).

`eq_completedBaseFieldMap` is `ringHom_eq_of_baseIntegers` (two ring homomorphisms
from \(F\) to a field that agree on the integers of \(F\) agree everywhere); the
domain instance on \(\breve{\mathcal O}\) that the fraction field needs is taken from
`fixedPoints_arithmeticFrobenius_pow`.
`FrobeniusFieldEmbedding.fieldMap_algebraMap` applies it to the composite of the
field map with \(F\to B\).

`isEmbedding_completedBaseFieldMap` takes the Frobenius field embedding \(T\) of the
first proof again. By `FrobeniusFieldEmbedding.fieldMap_algebraMap` its field map is
`completedBaseFieldMap F`, and the field map of every Frobenius field embedding is a
topological embedding (the field `isEmbedding` of `FrobeniusFieldEmbedding`).
