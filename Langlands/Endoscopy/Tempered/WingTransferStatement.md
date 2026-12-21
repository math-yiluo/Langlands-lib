# The generic coefficient from the transfer identity on a split even wing

`WingTransferStatement` is a conditional form of the argument in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv 2410.13504v3, §1.10 p. 30, Lemma 6.3.1 pp. 106–107 and Appendix D.2
pp. 181–182. It concerns one fixed inducing class on the connected Levi in
the split even orthogonal group of standard degree $2(m+1)$, with $m>0$.

## Geometry and spectral data

Complete the flag using either rational isotropic line in the binary plane.
The chart `e` and lift `w` must realize the completed blocks and signed
permutation `D`. A regrouping `β` presents the action on each cycle as
rotation with the indicated last twist. The chart `α` from the Levi to
the cycles must carry Haar measure to product Haar measure. The unipotent
axis condition identifies the restricted characters with the cycle
characters. In particular, when the final cut equals $m$, the final
$GL_1$ can occur in a cycle with other width-one factors.

The admissible inducing representation is equivalent in these coordinates
to the external tensor of irreducible admissible cycle representations.
Each cycle is equivalent to the repeated tensor of an admissible single
block with a specified Whittaker line. `IsBlockCharacterSource` provides
its ordinary, principal or composite character data. Only tempered ECR1
in strictly smaller degree is assumed in the induction hypothesis.
The composite alternative includes a separate character identity. The
one-block quotient and transfer data in those alternatives are hypotheses.

## Transfer and conclusion

Each factor has a finite weighted target character and `HasSingleTransfer`
for the specified orbital sums, measures and single-block test relation.
For all product tests with equal orbital sums at every parameter the
twisted character of the proposed extension $A$, on the source test
pulled back by $α$, must equal
$$
\sum_{a\in\prod_i L_i}\left(\prod_i q_i(a_i)\right)
  \Theta_{\boxtimes_i \tau_{i,a_i}}(g).
$$
The target measure is the product of the given $κ_i$. This is a hypothesis
on the whole product. The equality with the product of single-block
values on decomposable source tests is derived from it.

Assume both induced Whittaker spaces have dimension one and the given
functionals satisfy the two Jacquet value conditions and the Whittaker
equation for $R$. For the given splitting of the admissible induction, the
self-map formed with $R$ and $A$ is diagonal, its unique generic occurrence
has scalar one, and some nonzero test gives operator sum one. The statement
does not construct a chart, a lift or an endoscopic matching theory. It
uses no action on a disconnected enlargement of the wing Levi.
