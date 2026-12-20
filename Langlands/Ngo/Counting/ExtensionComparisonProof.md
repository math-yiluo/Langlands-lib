# Comparison of rational quotient counts over all finite extensions

`Langlands.Ngo.Counting.extensionComparison` proves
[`ExtensionComparisonStatement`](ExtensionComparison.md), the version of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 8.1.14,
pp. 140–141, for normalized masses of rational fppf quotient objects over
finite extensions \(E\) of the finite field \(k\). The proof combines two
theorems of the Library and uses no further geometric input:

- `finiteQuotientComparison` ([`FiniteQuotientComparisonProof`](FiniteQuotientComparisonProof.md))
  proves `FiniteQuotientComparisonStatement`: under the hypotheses of the
  statement, the degree \(n\) twist groupoids are finite for every
  \(n>0\), and equality of the normalized degree masses `degreeMass` in all
  large degrees implies equality in every positive degree;
- `extensionMass` ([`ExtensionMassProof`](ExtensionMassProof.md)) proves
  `ExtensionMassStatement`: when the twist groupoid in degree \([E:k]\) is
  finite, `IsExtensionMass` over \(E\) holds exactly for the degree mass in
  degree \([E:k]\).

## The proof

The theorem introduces the finite field \(k\), the two actions with their
hypotheses, the coefficient field \(K\) of characteristic zero, and the two
characters \(\chi,\chi'\) with their Frobenius invariance and finite order.
Write \(A_n\) and \(A'_n\) for the two degree masses in degree \(n>0\).

1. *Finiteness.* Applying `finiteQuotientComparison` to the two actions
   gives the finiteness of the twist groupoids `DegreeTwists k G a n` and
   `DegreeTwists k G' a' n` for every \(n>0\), together with the descent
   implication for \(A_n\) and \(A'_n\).
2. *Positive degree.* Every finite extension \(E\) of \(k\) is a finite
   dimensional \(k\)-vector space (`Module.Finite.of_finite`) and is
   nontrivial, so `Module.finrank_pos` gives \([E:k]>0\).
3. *Rational masses.* For each finite extension \(E\), `extensionMass`,
   applied with the finiteness from step 1 in degree \([E:k]\), shows that
   `IsExtensionMass k G a χ E m` holds if and only if \(m=A_{[E:k]}\), and
   likewise for the second action with \(A'_{[E:k]}\). Taking
   \(m=A_{[E:k]}\) gives existence and the forward implication gives
   uniqueness. This is the first conjunct of the statement.
4. *Large degrees.* Suppose that for every finite extension \(E\) with
   \(N\le[E:k]\) some \(m\) satisfies both predicates over \(E\). Let
   \(n>0\) with \(N\le n\). Mathlib's `FiniteField.galoisExtension k n` is a
   finite field extension of \(k\) of degree \(n\)
   (`FiniteField.finrank_galoisExtension`). The proof packages it as an
   extension \(E\) with \([E:k]=n\) and substitutes \([E:k]\) for \(n\). By
   step 3 the common \(m\) over \(E\) equals both \(A_n\) and \(A'_n\), so
   \(A_n=A'_n\). Hence the two degree masses agree in every degree
   \(n\ge N\), and the implication of step 1 gives \(A_n=A'_n\) for every
   \(n>0\).
5. *Every extension.* For an arbitrary finite extension \(E\), step 2 gives
   \([E:k]>0\), so \(A_{[E:k]}=A'_{[E:k]}\) by step 4. By step 3 the scalar
   \(A_{[E:k]}\) satisfies both predicates over \(E\), and any scalar
   satisfying the first predicate equals it. This is the unique common
   scalar over \(E\), and \(E=k\) is included.

The degree masses take a proof of finiteness as an argument. Proofs of the
same proposition are definitionally equal, so the masses obtained with the
finiteness proofs of steps 1 and 3 are the same terms.
