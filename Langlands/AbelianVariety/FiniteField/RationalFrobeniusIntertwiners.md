# Rational Frobenius intertwiners

For an abelian scheme \(A\) over a finite field \(k\), the module defines
the integral and rational Tate actions of the \(k\)-Frobenius at the
algebraic closure. The submodule `rationalTateHomFrobenius A B ℓ` consists
of the \(\mathbb Q_\ell\)-linear maps that intertwine these actions.

The minimal polynomial of Frobenius is taken in its commutative rational
algebra. When the rational endomorphism algebra is finite dimensional,
Frobenius is integral over \(\mathbb Q\). Reducedness makes its
minimal-polynomial ideal radical, so the polynomial is squarefree and
hence separable. The rational Tate action takes the Frobenius generator
to the Frobenius operator and transports the annihilating relation.
Semisimplicity follows from the squarefree annihilating polynomial over
\(\mathbb Q_\ell\).

For two such abelian schemes, `finrank_rationalTateHomFrobenius_eq`
applies the semisimple intertwiner dimension calculation to the common
rational characteristic polynomial of each Frobenius. The same
dimension therefore occurs at any two primes invertible in \(k\).

For abelian varieties in the Tate theorem statement,
`tateHomGalEquivLinearIntertwiners` first identifies Galois-equivariance
with commuting with Frobenius, then conjugates the maps by the integral
Tate module equivalences. The geometric rank theorem supplies finite
free integral Tate modules at an invertible prime. Since \(\mathbb
Q_\ell\) is flat over \(\mathbb Z_\ell\), extension of scalars commutes
with the intertwiner kernel. This gives `extendTateHomGal`, whose value
on a pure tensor is the coefficient times the extension of the
transported integral map. The integral equivariant Hom module is a
submodule of a finite free Hom module over the principal ideal domain
\(\mathbb Z_\ell\), so its rank equals the dimension after extension.
Consequently `finrank_tateModuleHomGal_eq` gives prime independence for
the rank of the target of the integral comparison.

The Frobenius algebra argument and dimension comparison follow Tate,
*Endomorphisms of abelian varieties over finite fields*, Invent. Math. 2
(1966), §2, printed pp. 138–139, including equations (4) and (5).
[Published article](https://doi.org/10.1007/BF01404549)

## Axiom audit

```text
'Langlands.AbelianScheme.frobeniusMinimalPolynomial_separable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.aeval_rationalTateFrobenius_frobeniusMinimalPolynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.rationalTateFrobenius_isSemisimple' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.finrank_rationalTateHomFrobenius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.integralTateAtClosure_free_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.RationalFrobeniusIntertwiners.0.Langlands.AbelianVariety.tateModuleEquiv_integralTateFrobenius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.tateHomGalEquivLinearIntertwiners_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.extendTateHomGal_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateModuleHomGal_free_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.finrank_tateModuleHomGal_eq_finrank_rationalTateHomFrobenius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.finrank_tateModuleHomGal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```
