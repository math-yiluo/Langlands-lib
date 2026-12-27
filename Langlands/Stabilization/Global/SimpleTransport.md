# Relative Weyl maps on a simple coordinate

In the proof of Corollary 2.1.2 of Arthur, *The Endoscopic Classification
of Representations*, §2.1, pp. 61–62, the image of (2.1.11) on a simple
coordinate involves the stabilizer of a proper pair. `SimpleTransportStatement`
calculates the relative Weyl maps in standard block charts for this step.
It treats transport between two flags, so taking the flags equal also
compares their stabilizers. It concerns the Weyl action on blocks. The
realization of these maps on orbital integrals, the auxiliary multipliers
and the occurrence of a particular Levi in a local family are separate
geometric questions.

For cuts $c,d$ on $n$ axes, `Twisted b c d` uses the absolute type A
[levels](../../Endoscopy/Classical/TitsUnitary.md) with negative reversal.
Thus the permutation is unsigned, commutes with the involution and takes
the positive Levi roots at $c$ onto those at $d$. The letter `b` specifies
the linear size, $2n$ for `.sp` and $2n+1$ for `.oddSO`. A
[block map](../../Endoscopy/Classical/TitsBlocks.md) reads a source block
at each target block, with equal width and a sign specifying duality.

* `Match` requires the same block map for the absolute type A permutation
  and the signed relative permutation in type B or C. Each relative map
  has exactly one partner in either direction. The relation respects
  composition. The type A size and the type B or C root system can be
  chosen independently. For standard dual embeddings one uses $2n$ for
  the odd special orthogonal group and $2n+1$ for the symplectic group.
* `MatchD` uses linear size $2(m+1)$ for the even orthogonal group. Work
  over fields of characteristic different from two with a root $r$ of
  the discriminant parameter $\delta$ in the splitting field. Use the
  [chart cuts and turns](../../Endoscopy/Classical/TitsEvenAction.md) of
  the two standard flags $s,t$. Adjoin a bit $z\in\mathbb Z/2$ to the
  twisted map, permitting $z\ne0$ only when a residual axis remains.
  This gives a bijection with relative signed maps in both components.
  Bits add under composition. A map with block part $B$ has an even
  number of sign changes precisely when
  $$B.\mathrm{parity}+z+\mathrm{turnParity}(s,r)+\mathrm{turnParity}(t,r)=0.$$
  Here the block parity counts the total width of the dualized blocks
  modulo two. Thus a change of wing also enters the component test.

These correspondences involve no measure or transfer-factor normalization.
