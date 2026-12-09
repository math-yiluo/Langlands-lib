# Kottwitz's determinant condition under a change of basis of the order

Kottwitz's determinant condition compares the polynomial
\(\det(X_1 i(\alpha_1)+\dots+X_t i(\alpha_t)\mid\operatorname{Lie}(B))\)
with a prescribed polynomial \(f(X_1,\dots,X_t)\) whose image over the
complex numbers is the corresponding determinant on the Hodge
eigenspace. [R. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §5, pp. 389–390](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
Here \(\alpha_1,\dots,\alpha_t\) is a chosen basis of the order. For
the prime-local datum `HarrisKottwitzPrimeLocalDatum` and its condition
`HarrisKottwitzPrimeLocalDatum.DeterminantCondition`, this module shows
that the condition does not depend on that choice, once the prescribed
polynomial is changed to match.

## Linear substitution

All results rest on one identity of multilinear algebra. Let
\(f'_k=\sum_j m_{kj}f_j\) be linear combinations of endomorphisms of a
finite free module. Then \(\det(\sum_k X_k f'_k)\) is obtained from
\(\det(\sum_j X_j f_j)\) by the substitution
\(X_j\mapsto\sum_k m_{kj}X_k\), since
\(\sum_k X_k f'_k=\sum_j(\sum_k m_{kj}X_k)f_j\).

- `HodgeDeterminant.polynomial_linearCombination` states this for the
  determinant polynomial `HodgeDeterminant.polynomial` of a family of
  endomorphisms in a basis. It applies `polynomial_sum_smul_family` to the same linear substitution.
- `HodgeDeterminant.map_linearForm` is the helper identity
  \(\varphi(\sum_k c_k X_k)=\sum_k\varphi(c_k)X_k\) for a ring
  homomorphism \(\varphi\) applied to the coefficients.
- `kottwitzHodgeDeterminant_linearCombination`: Kottwitz's complex
  determinant polynomial `kottwitzHodgeDeterminant` of rational linear
  combinations \(a'_k=\sum_j q_{kj}a_j\) is the substitution of that of
  \(a\). The proof evaluates both sides at every point
  (`MvPolynomial.funext`), applies `eval_kottwitzHodgeDeterminant`, and
  moves the rational scalars through \(\mathbb C\otimes_{\mathbb R}
  (\mathbb R\otimes_{\mathbb Q}A)\).
- `kottwitzReflexDeterminant_linearCombination` and
  `kottwitzReflexDeterminantBaseChange_linearCombination` give the same
  identity over the reflex field and after any coefficient map. The
  first follows from the complex identity by the uniqueness of descent,
  `kottwitzReflexDeterminant_unique`.

## The prime-local datum

Let `Dat` be a prime-local datum at \(p\). For families \(b\) and
\(b'_k=\sum_j m_{kj}b_j\) of `Dat.order` with
\(m_{kj}\in\mathbb Z_{(p)}\), `substitution m` is the substitution
\(X_j\mapsto\sum_k m_{kj}X_k\) over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\).

- `primeLocalRingOfIntegersToField_algebraMap`: on
  \(\mathbb Z_{(p)}\), the inclusion
  \(\mathcal O_K\otimes\mathbb Z_{(p)}\to K\) is the inclusion through
  \(\mathbb Q\).
- `map_substitution`: suppose a polynomial over
  \(\mathcal O_K\otimes\mathbb Z_{(p)}\) maps to the reflex determinant of
  \(b\) in \(K\). Then its substitution maps to the reflex determinant
  of \(b'\).
- `restrictScalar_baseScalars` and `liePSectionOrderAction_smul`: the
  action of the order on sections of \(\operatorname{Lie}(B)\) over an
  open \(V\) is semilinear. The scalar \(r\in\mathbb Z_{(p)}\) acts
  through the sections of the structure morphism over \(V\).
- `liePSectionDeterminant_linearCombination`: on every finite free chart
  of \(\operatorname{Lie}(B)\) and every smaller open, the determinant
  polynomial `liePSectionDeterminant` of \(b'\) is the substitution of
  that of \(b\), with coefficients mapped to the sections.

`DeterminantConditionWith Dat s B i b f` is Kottwitz's condition for a
finite family \(b\) of the order and a polynomial \(f\) over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\). It requires that on every finite
free chart and every smaller open, `liePSectionDeterminant` of \(b\)
equals \(f\) mapped to the sections. Then:

- `determinantCondition_iff_with`: `Dat.DeterminantCondition` is the
  condition for `Dat.basis` and `Dat.determinant`, by definition.
- `DeterminantConditionWith.linearCombination`: the condition for
  \((b,f)\) implies the condition for \((b',\) `substitution m f`\()\).
- `determinantCondition_iff_of_basis`: let \(b'\) be any basis of
  `Dat.order`. Let \(f'\) be any polynomial over
  \(\mathcal O_K\otimes\mathbb Z_{(p)}\) whose image in \(K\) is the
  reflex determinant of \(b'\). Then `Dat.DeterminantCondition` holds if
  and only if the condition for \((b',f')\) holds.

  For the proof, write \(b'\) in `Dat.basis` and `Dat.basis` in \(b'\)
  through the coordinate maps `Basis.repr`. The substituted polynomials
  are \(f'\) and `Dat.determinant`. In each case the polynomial is fixed
  by its image in \(K\), using `map_substitution` and
  `determinant_eq_iff`. Applying
  `DeterminantConditionWith.linearCombination` in both directions gives
  the equivalence.
