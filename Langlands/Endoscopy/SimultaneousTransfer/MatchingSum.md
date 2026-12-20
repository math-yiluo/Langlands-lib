# Two formulas for a matching row

`Langlands.Endoscopy.SimultaneousTransfer.matchingSum` proves
[`MatchingSumStatement`](MatchingRows.md#evaluation). Fix a row indexed by an
auxiliary point $\delta_1$ over a nonarchimedean local field of characteristic
zero. Let $R$ be the supplied finite set of representatives of its matching
rational orbits. For a source point $p$ write $Z_p$ for the full stabilizer
in $G(F)$, $H_p$ for the rational points of the algebraic identity component
and $k_p=[Z_p:H_p]$. Let $I_H(p,f)$ and $I_Z(p,f)$ denote the
[discriminant-normalized orbital integrals](Source.md#measures-and-tests)
using $H_p\backslash G(F)$ and $Z_p\backslash G(F)$ respectively.

For a Schwartz–Bruhat test $f$ the row has the two values

$$
 d(\theta^*)^{1/2}\sum_{p\in R}
 \frac{\Delta(\delta_1,p)I_H(p,f)}{k_p}
 \;=\;
 d(\theta^*)^{1/2}\sum_{p\in R}\Delta(\delta_1,p)I_Z(p,f).
$$

The character $\omega$ is trivial on $Z_p$ for every match, including points
outside $R$. When the matching locus is empty both sums are zero.

## The stabilizer character

`Factors.centralizer_le_ker` fixes any match $p$. Its extended factor is
the value of a complex unit. For $z\in Z_p$ apply `Factors.law` with the
same auxiliary point twice and central element $1$. The identity witnesses
geometric conjugacy, and twisted conjugation by $z$ fixes $p$. The resulting
identity is

$$
 \Delta(\delta_1,p)=\omega(z)\Delta(\delta_1,p).
$$

Cancellation gives $\omega(z)=1$. This argument uses the factor law directly,
so the separate `OrbitalCharacterStatement` premise is unnecessary here.

## Expanding the row

`Factors.row_apply` distributes `Finsupp.linearCombination` over the sum
of singletons defining `Factors.coeff`. The singleton at $p$ acts by its
coefficient times the source form `Source.normalized` at $p$. Evaluating
at $f$ and factoring out [`NormData.twistRoot`](GeometricNorm.md) leaves
$\Delta(\delta_1,p)(k_p^{-1} I_H(p,f))$ in each summand.

The coefficient uses `componentIndex`, the cardinality of $H_p\backslash Z_p$.
Inversion $H_p z\mapsto z^{-1}H_p$ identifies this set with the coset space
used by `Subgroup.relIndex`. In Lean, [`componentIndex_eq_relIndex`](OrbitWeights.md) applies
`Nat.card_congr` to `QuotientGroup.quotientRightRelEquivQuotientLeftRel`.
Reindexing the finite sum by the subtype of members of $R$ and moving the
inverse to the denominator gives exactly
[`Weighted.transferredRegularSum`](../Weighted/RegularSupport.md).

## Passing to the full quotient

By [`schemeCentralizer`](SchemeCentralizer.md) each element of $Z_p$ lifts
to a rational point of the represented centralizer. The model at a regular
point is commutative, so the lifts commute and their images commute. Thus
`RegularModel.commute` applies in particular to $z\in Z_p$ and $a\in H_p$.

`Source.inv_index_mul_normalized` applies the supplied
[`CentralizerIndexStatement`](Centralizer.md#relative-measure) using this
commutation, `rationalTwist_isTopological`, continuity of the character and
of $f$, and the component measures in `Source.components`. The latter give
counting measure on $H_p\backslash Z_p$. For the integrals before
discriminant normalization the index identity gives $k_p^{-1}O_H=O_Z$.
Multiplying by the common square root of the discriminant gives
$k_p^{-1} I_H(p,f)=I_Z(p,f)$. Substitution term by term proves the second
formula.

The fixed-row calculation takes the convergence data and the transversals
as given. It uses only the source measure comparison above. The further
`NormData.CompatibleMeasures` assumption enters the formulation of transfer
but is unused in this calculation. The theorem makes no existence claim
for a transfer of $f$.

The factor law and the neutral quotient formula are from Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
I.2.1 p. 28 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The second formula implements the alternative quotient discussed on p. 34
with the stated counting measure convention.
