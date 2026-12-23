# The doubled split binary packet on the local table

`BinaryTableStatement` concerns a `LocalSystem` at the local Weil group of
a $p$-adic field $F$. Fix reciprocity data, a split binary parameter and a
weight $\chi$ as in `BinaryWeight`, with $\chi=\chi^{-1}$. Use the key of
this parameter throughout. Assume the following data at the key.

* The good family consists of two isomorphic lines (`DoubleBlock`).
* The determinant action is realized on the table (`EvenAction`).
* ECR1 holds and `BinaryTransfer` supplies matching principal tests whose
  twisted traces recover the Weil trace on torus translates at cofinally
  small compact open levels.
* An `IndexTwo` involution $\epsilon$ acts on the identity subgroup by
  inversion.

There are exactly two packet occurrences. The labels are distinct, the
pairing is bijective, and both models are unitarizable. For some split
torus coordinate let $\mu$ be the transport of $\chi$ to the identity
subgroup. There is a common sign $\kappa$ such that the two models
split smooth induction of $\mu$ with reflection eigenvalues
$\kappa\langle e_c,\pi_j\rangle$ for either block coordinate $c$.

At every compact open level $K$ inside a suitable open subgroup of the
identity subgroup, let $f$ be left translation by $\epsilon$ of the
Haar-normalized indicator of $K$. This test satisfies the support
condition at $e_c$. The table distribution there evaluates to $\kappa$.
If ECR2 holds, the product of the connected factor values for **any**
matching pair for $f$ equals $\kappa$. This last assertion does not supply
a matching pair or compute its value from orbital integrals.

This specializes the two character relations and full orthogonal group
convention of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, §1.6, pp. 21–22, to the split case of Example 4.4.1,
p. 89. The torus translate comparison and determinant action are explicit
inputs to this derived criterion.
