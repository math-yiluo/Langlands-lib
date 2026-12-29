# Independence of the representative of a finite cover label

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§2.3, Construction 2.3.3, Fact 2.3.5 and Construction 2.3.7 (pp. 21–23),
uses labels $(z,[c])$ modulo adjoint coboundaries. In §3.1, (3.1.3)
(pp. 46–47), the change of adapted pinning gives such a coboundary.
The full torus presentation in `LabelTransitionStatement` uses the dual
of the group of pairs before passing to this quotient. Consequently the
evaluation characters on its kernel may depend on the representative.

Fix a torus presentation `P` over $G$, a lattice map $f$ and torus inputs
`L`, `J` for $T$ and $U$. Use the full row `L.fullRow f` and a splitting
$\sigma$ over the torus map of `P` satisfying `IsTorusSplitting` for the
given $d:U\to T$. Assume centrality of the resulting extension $E$.
For $n>0$, take two pairs $p,p'$ killed by $n$ with the same image in
`HyperClass f`. Form $R,R'$ by pushing $E$ out along their respective
evaluations into $\mu_n(\mathbb C)$.

The derived assertion gives a unique topological group isomorphism
$R\to R'$ over the identity of $G$ and under the identity of $\mu_n$
that intertwines both of the following maps into the two covers.

* The simply connected lift is `P.scLift` followed by finite pushout.
* The lift from the universal torus cover first uses `toFamily`, then
  `P.torusLift`, then finite pushout.

This is the case of the trivial Weil cochain in the comparison of §2.3.
The ratio has trivial first component and a coboundary as second component,
so the correction can preserve both lifts. Uniqueness corresponds to the
generation of the cover by these images together with the kernel. The
presentation, torus inputs and splitting stay fixed throughout.
