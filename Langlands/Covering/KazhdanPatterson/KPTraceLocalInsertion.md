# Local convolution through the two central integrations

For a map $j:X\to Y$ into a group, `kpTraceInsert` sends a function $k$ to
$$
 y \longmapsto \int_X b(x) k(j(x)^{-1}y)\,d\nu(x).
$$
This is the convolution needed for a local Hecke operator embedded in a
global action. The following identities use a continuous map $j$ and a
continuous compactly supported weight $b$.

* `kpTraceInsert.split` commutes insertion with `kpTraceNormalizedSplit`
  for a continuous compactly supported $k$. After the splitting $Y\simeq
  P\times M$, the insertion on $M$ uses the second component of $j$.
  `kpTraceNormalizedSplit_translate` accounts for the first component.
* `kpTraceInsert.cut` commutes insertion with `kpTraceCutoffAverage` for a
  continuous $k$, continuous character and continuous compactly supported
  cutoff. Here centrality allows the two translations to commute.
* `kpTraceInsert.integral` computes the integrated action of the inserted
  test for a representation by continuous linear maps and a vector with
  continuous orbit. For continuous compactly supported $k$, it gives the
  local operator acting on the integrated action of $k$ at that vector.
  The change of variable by left multiplication uses left Haar invariance.

Each argument interchanges two integrals by proving compact support of the
joint continuous integrand. For the split and action integrals the relevant
group variable belongs to $j(\operatorname{tsupp} b)\operatorname{tsupp} k$
or its projection. For the cutoff integral the two weights give separate
compact support bounds.
