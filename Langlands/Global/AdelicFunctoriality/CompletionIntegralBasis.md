# Integral bases of completions of number fields

Let \(L/K\) be an extension of number fields, \(v\) a finite place of
\(K\) (a height-one prime of \(\mathcal O_K\)) and \(w\) a finite place of
\(L\) above \(v\) (`FinitePlacesAbove L v`). The ring of integers
\(\mathcal O_w\) of the completion \(L_w\) is a free module of finite rank
over the ring of integers \(\mathcal O_v\) of \(K_v\), and a basis of
\(\mathcal O_w\) over \(\mathcal O_v\) is a basis of \(L_w\) over \(K_v\).
In such a basis an element of \(L_w\) is integral exactly when all of its
coordinates are integral. This is the standard fact that a finitely
generated torsion-free module over a discrete valuation ring is free (for
instance Serre, *Local Fields*, Ch. I, §4, and Ch. II, §2).

## Main statement

`CompletionIntegralBasisStatement`: for number fields \(K\), \(L\) with
\(L\) a \(K\)-algebra, a finite place \(v\) of \(K\) and a finite place
\(w\) of \(L\) above \(v\), there is a \(K_v\)-basis \(b\) of \(L_w\),
indexed by `Fin (Module.finrank K_v L_w)`, such that
\(z \in \mathcal O_w\) (`q.1.adicCompletionIntegers L`) exactly when every
coordinate \(b.\mathrm{repr}(z)_i\) lies in \(\mathcal O_v\)
(`p.adicCompletionIntegers K`).

`completionIntegralBasis` proves it by `exists_basis_adicCompletionIntegers`.

## Proof of `exists_basis_adicCompletionIntegers`

- \(L_w\) is finite-dimensional over \(K_v\) (`local_finite`), and
  \(\mathcal O_w\) is finite over \(\mathcal O_v\) (the scoped instance
  `localFinite` of `Langlands.Global.AdelicFunctoriality.IntegralTopology`)
  and flat, hence free over the local ring \(\mathcal O_v\)
  (`Module.free_of_flat_of_isLocalRing`).
- The inclusion \(f : \mathcal O_w \to L_w\) is a localization at the
  nonzero elements of \(\mathcal O_v\): every \(z \in L_w\) is algebraic
  over \(\mathcal O_v\), so some nonzero \(y \in \mathcal O_v\) makes
  \(y z\) integral over \(\mathcal O_v\), hence over \(\mathcal O_w\), and
  \(y z \in \mathcal O_w\) because \(\mathcal O_w\) is integrally closed.
- A basis \(\beta\) of \(\mathcal O_w\) over \(\mathcal O_v\) therefore
  gives a \(K_v\)-basis \(b_0\) of \(L_w\)
  (`Module.Basis.ofIsLocalizedModule`) whose coordinates on
  \(\mathcal O_w\) are the \(\beta\)-coordinates. Reindexing by the
  cardinality equality with `Module.finrank K_v L_w` gives \(b\).
- If \(z \in \mathcal O_w\), its \(b\)-coordinates are its
  \(\beta\)-coordinates and lie in \(\mathcal O_v\). Conversely, if all
  coordinates lie in \(\mathcal O_v\), then \(z = \sum_j c_j\,\beta_j\)
  with \(c_j \in \mathcal O_v\) and \(\beta_j \in \mathcal O_w\), so
  \(z \in \mathcal O_w\).
