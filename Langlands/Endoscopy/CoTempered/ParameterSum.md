# Existence and recognition of a sum of L-representations

`ParameterSumStatement` is a linear algebra step for recovering the parameter presentations in the good-parity reduction of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120.

For any multiset \(M\) of L-representations with degrees over the same local field, there is an L-representation of degree \(n\) realizing \(M\) in the sense of `StandardParameter.Realizes` if and only if the degrees in \(M\) sum to \(n\). The empty multiset is allowed.

Suppose in addition that every L-representation over this field has a completely reducible matrix action. Then an L-representation \(\phi\) of degree \(n\) realizes \(M\) if and only if
\[
 \chi_\phi(w)=\sum_{\sigma\in M}\chi_\sigma(w)
\]
for every element \(w\) of the full Langlands group, counting multiplicities.
