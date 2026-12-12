# Recovering the character at star elements from the linear lift

For the full group \(\mathrm{GL}_r(F)\), `kpStarCharacterTransform` solves the
[character identity](KPCharacterLift.md) for the value on the cover. For a
complex function \(b\) on the linear group its value at \(x\) is

\[
  \frac{(d_F(d_r)|n|_F^{r/2})^{-1}
        \displaystyle\sum_{t^n=x^n}\Delta(t)\,b(t)\,\varepsilon(x^*/t^*)}
       {\Delta(x^n)}.
\]

Here \(F\) is a nonarchimedean local field, \(n\) is nonzero in \(F\), and
\(x^*\) uses `kpTwistedStarMap` for the supplied cocycle \(K\), pairing \(H\)
and twist \(c\). The coefficient character is faithful. The definition uses
Lean's `finsum` and division on all inputs. Its character interpretation is
restricted to regular semisimple \(x^n\).

## Proof of the character formula

`kpWeylDiscriminantFactor_pos` uses
[`det_ordinaryWeylDifferential`](../../BaseChange/OrdinaryWeylDifferential.md).
At a regular semisimple element the determinant of the ordinary Weyl
differential is a unit and equals the Weyl discriminant. Taking its normalized
absolute value and then the square root gives a strictly positive real number.

Suppose `IsKPCharacterLift` holds for \(\rho\) on the cover and \(\pi\) on the
linear group. `IsKPCharacterLift.hasCharacterValue_star` takes any \(b\) giving
character values of \(\pi\) at every \(t\) with \(t^n=x^n\). The lift relation
supplies a value \(a\) at \(x^*\) and a possibly different function \(b'\).
On that fibre `HasCharacterValue.unique` gives \(b(t)=b'(t)\). Two applications
of `finsum_congr` identify the sums, first at each \(t\) and then for each proof
of the power equality. Dividing by the nonzero \(\Delta(x^n)\) identifies the
transform with \(a\). The argument uses no choice of values away from the fibre
and no separate count of its elements.

## Consequence for uniqueness

`kpCoverLiftUniqueness_of_starCharacterDetermination` proves the implication
from [determination by star values](KPStarCharacterDeterminationStatement.md)
to [covering lift uniqueness](KPCoverLiftUniquenessStatement.md). At each
regular semisimple power, take the function \(b\) furnished by the first lift.
Both lifts have the same linear representation, so the character formula
applies to both with this one \(b\). Their common value at \(x^*\), their common
central character and the irreducibility and admissibility from the lift
relations give the isomorphism by the assumed determination criterion.
The implication retains the full field, rank and cover hypotheses of those
two statements. The criterion itself is a premise of this result.

## Source

J. Zou, *Local metaplectic correspondence and applications*, Math. Z. **305**
(2023), article 43, §3.1, pp. 9–10 of 33, equation (3.2) and Remark 3.2.
The transform is the algebraic rearrangement of (3.2) for the one-block case.
The separation of the character calculation from the determination criterion
expresses the two steps of Remark 3.2.
Literature ID `zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`.
