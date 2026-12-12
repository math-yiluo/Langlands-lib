# Scalar powers in the adelic cover

Flicker and Kazhdan, *Metaplectic correspondence* (1986), §6, pp. 60–61,
relate the linear and genuine central characters by evaluating the latter on
the section at scalar powers. This module constructs the corresponding map of
ideles for the adelic cocycle with the `WeilHilbertSymbol` convention. The
construction is derived from the torus pairing and the class-two power formula.

## Formula

Let $K$ be a number field containing the required primitive root, $n>0$ the
covering degree, $r$ the rank and $c$ the determinant twist. Use the level
splittings of `kpNumberFieldAdelicCocycleData` and assume the kernel maps
send each Steinberg defect to the inverse of the indicated place pairing.
Write $H$ for `ideleHilbertPairing`, in arithmetic convention, and $i$ for
the coefficient inclusion. For an idele $a$, choose any lift $x$ of $aI_r$.
`WeilHilbertSymbol.adelicScalarPowerHom` sends $a$ to

$$
i\left(W(H(a,a))^{\binom n2}\right)x^n,
\qquad W(z)=z^{\binom r2}(z^{r^2})^c.
$$

`scalarSymbolWeight` counts the pairs of indices in increasing order and
includes the determinant contribution. The torus pairing in the cover uses
$H^{-1}$. This accounts for the positive power of $H$ in the correction.
`adelicScalarPower_eq` follows from `kpRootPowerLift_eq` with the second
lift in the commutator equal to the identity. The projection is $a^n I_r$.
The commutator of $x$ with any element belongs to the central kernel, killed
by $n$, hence $x^n$ is central.

## Multiplication and continuity

Skew symmetry makes the self-pairing multiplicative. On scalar tuples the
commutator pairing is the ratio of a symbol weight to its inverse. Raising
the first tuple to $\binom n2$ thus makes the commutator pairing trivial,
since $2\binom n2=n(n-1)$. By `kpIdelicDiagonal_commute_iff`, the corresponding
power of the first lift commutes with the second. The central commutator
power formula `mul_pow_mul_commutatorElement_pow_choose` now gives
$(xy)^n=x^ny^n$ on these lifts.

`eventually_ideleHilbertSelf_eq_one` uses an open neighborhood on which
all components are integral units. It is obtained by restricting both the
adele and its inverse. At every tame place the symbol of two such units
is trivial. At the finitely many remaining places one can further restrict
the components to local $n$-th powers by `image_pow_mem_nhds_one_placeCompletion`.
Under the local topological group, local homeomorphism and almost-everywhere
open level hypotheses of `continuous_kpRootPowerLift`, the corrected map
therefore agrees near the identity with a continuous map. As a homomorphism
it is continuous everywhere.

## Restrictions

`adelicScalarPower_principal` evaluates the map at a principal idele $b$
as the given rational splitting at $b^n I_r$, by Hilbert reciprocity.
For a single-place idele the product of symbols reduces to the factor at
that place. The identity `sectionMap_diagonalUnits_pow` gives the correction
for the local scalar lift. `adelicScalarPower_place` applies this in normalized
Bruhat coordinates, and `adelicScalarPower_finite` transports the coefficient
through the equivalence of roots of unity at a finite place. Finally
`adelicScalarPower_twisted` identifies this last formula with the twisted
embedding used for finite-place central matching in positive rank.
These are identities for the scalar power map. Extension of a character to
the full adelic center requires additional arguments.
