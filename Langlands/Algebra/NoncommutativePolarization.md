# Polarization in a noncommutative ring

For elements \(x_0, \dots, x_{n-1}\) of an arbitrary ring \(R\), not
necessarily commutative, the module proves the polarization identity
\[
  \sum_{\pi \in S_n} x_{\pi(0)} x_{\pi(1)} \cdots x_{\pi(n-1)}
  \;=\; \sum_{T \subseteq \{0, \dots, n-1\}} (-1)^{\,n - |T|}
  \Bigl(\sum_{i \in T} x_i\Bigr)^{n}
\]
(`sum_perm_prod_eq`). The left side is the sum of the ordered products
over all permutations. The right side multiplies by the integer
\((-1)^{n-|T|}\). In a commutative ring the left side is
\(n!\, x_0 \cdots x_{n-1}\), and the identity is the classical
polarization formula for the monomial \(x_0 \cdots x_{n-1}\).

## Proof

1. `sum_pow_eq_sum_fun`: for a finite set \(T\) of indices, the power
   \(\bigl(\sum_{i \in T} x_i\bigr)^n\) is the sum of the ordered
   products \(x_{f(0)} \cdots x_{f(n-1)}\) over all maps
   \(f : \{0, \dots, n-1\} \to T\). The proof is by induction on \(n\).
   It writes \(\bigl(\sum_T x_i\bigr)^{n+1}\) as
   \(\bigl(\sum_T x_i\bigr)\bigl(\sum_T x_i\bigr)^n\) and identifies the
   pairs (first letter, remaining map) with maps on \(n+1\) points
   through `Fin.consEquiv`.
2. `sum_supset_neg_one_pow`: for a map
   \(f : \{0, \dots, n-1\} \to \{0, \dots, n-1\}\), the sum of
   \((-1)^{n-|T|}\) over the sets \(T\) containing the image of \(f\) is
   \(1\) if \(f\) is surjective and \(0\) otherwise. Passing to the
   complements \(T^c\), this is the sum of \((-1)^{|V|}\) over the
   subsets \(V\) of the complement of the image. That sum is
   `Finset.sum_powerset_neg_one_pow_card`, which is \(1\) for the empty
   set and \(0\) otherwise.
3. `sum_perm_prod_eq`: expand each power on the right by step 1 and
   exchange the two sums. The coefficient of the ordered product of a map
   \(f\) is then the sum of step 2. So only the surjective maps remain,
   each with coefficient \(1\). A map from a finite set to itself is
   surjective exactly when it is a permutation, which gives the left side.
