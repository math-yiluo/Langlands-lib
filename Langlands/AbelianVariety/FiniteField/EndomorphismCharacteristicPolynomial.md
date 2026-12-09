# The common characteristic polynomial on the rational Tate modules

Let \(A\) be an abelian scheme of relative dimension \(g\) over a field \(k\)
and let \(f\) be an endomorphism. The ring homomorphism
`rationalTateIntegralEndAction` restricts the rational endomorphism action to
integral endomorphisms. It sends \(f\) to its rational Tate map at the
algebraic closure of \(k\).

`endomorphismEulerDegree_eq_tateDet` identifies the Euler degree with the
determinant of the rational Tate map at every prime \(\ell\) invertible in
\(k\). The Euler degree equals the finite flat rank for isogenies by
`endomorphismEulerDegree_isogeny`. It is zero on other endomorphisms by
`endomorphismEulerDegree_eq_zero_of_not_isogeny`.

The proof verifies `DegreeData` in a basis of the rational Tate module.
Euler degrees are polynomial along lines. On isogenies the finite flat
rank is multiplicative and has the same \(\ell\)-adic norm as the Tate
determinant. The Tate determinant is zero for other endomorphisms.
`DegreeData.det_eq` then gives the determinant identity. Evaluating it on
\(n \cdot 1 - f\) for all natural numbers \(n\) identifies the rational
Euler degree polynomial with the Tate characteristic polynomial, which
proves `exists_rationalEndomorphismCharacteristicPolynomial`.

For `exists_integralEndomorphismCharacteristicPolynomial`, assume that
\(\operatorname{End}(A)\) is a finite \(\mathbb Z\)-module. Each \(f\) then
satisfies a monic polynomial over \(\mathbb Z\), as does its Tate action.
At one invertible prime, extend scalars to the algebraic closure of
\(\mathbb Q_\ell\). Each root of the characteristic polynomial is an
eigenvalue and satisfies the same monic equation. The coefficients of the
characteristic polynomial are therefore integral over \(\mathbb Z\).
Injectivity of the scalar maps gives integrality of the coefficients of
the rational Euler degree polynomial. Since \(\mathbb Z\) is integrally
closed in \(\mathbb Q\), these coefficients come from \(\mathbb Z\).
The resulting polynomial is monic of degree \(2g\). It evaluates to the
Euler degree of \(n \cdot 1 - f\) for every natural \(n\), and its scalar
extension is the characteristic polynomial at every invertible prime.

The determinant comparison and integrality are the corresponding parts of
Mumford, *Abelian Varieties*, 2nd ed. (1974), §19, Theorem 4, printed
pp. 180–182 (PDF pp. 191–193). The formal proof of the determinant
comparison uses `DegreeData.det_eq` with Euler degree polynomiality.

## Axiom check

```text
'Langlands.AbelianScheme.rationalTateIntegralEndAction_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial.0.Langlands.AbelianScheme.natCast_ne_zero_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial.0.Langlands.AbelianScheme.rationalTateAtClosure_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.rationalTateAtClosure_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial.0.Langlands.AbelianScheme.degreeData_tate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.endomorphismEulerDegree_eq_tateDet' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial.0.Langlands.AbelianScheme.map_degreeLine_eq_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.exists_rationalEndomorphismCharacteristicPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial.0.Langlands.AbelianScheme.isIntegral_charpoly_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial.0.Langlands.AbelianScheme.exists_invertible_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.endomorphismEulerDegree_eq_zero_of_not_isogeny' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.exists_integralEndomorphismCharacteristicPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
```
