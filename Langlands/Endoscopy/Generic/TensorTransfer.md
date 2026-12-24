# Transfer from three families of orbital rows

`TensorTransferStatement` is a sufficient criterion for the regular orbital
comparison in AGIKMS, arXiv:2410.13504v3, Appendix D.3, pp. 183–187,
when the endoscopic group is a product. The source and both target factors
have individual character germs $A,B,B'$ and the target has a tensor
expansion $T$. The statement uses the specified topologies, actions and
Haar measures, including right invariance for the two factors.

Given two families of rows $Z,Z'$ on the factor Lie algebras with a common
index set, there is a family of product rows $W$ satisfying `TensorRow`
at each index. Every such family has distribution $Z_i\otimes Z'_i$ at
index $i$. For source rows $X$ indexed by the same set the remaining
assertion uses the following hypotheses.

* Fix Weil data for the source and product, the two Kottwitz identities,
  and factors $\Delta$ whose value at the designated source orbit $r_0$
  equals the normalized nilpotent factor with last argument one.
* Assume `CosetVolumes`, `CosetIntegrals` with scalar $\Delta(r_0)^{-1}$,
  and `OrbitalNeighborhoods` for $X,W$ and the group matching predicate.
  Require an invariant fiber in each of the three individual Lie algebras.
  The source regular codimension is the sum of the factor codimensions.
* Fix a common base index and a scalar satisfying the stated contraction
  conditions. At all sufficiently large dilation indices the three
  normalized rays at the base index equal rows at a new common index
  multiplied respectively by $zw,z,w$ for some complex scalars $z,w$.
  Require regular slices at the base index with weights $\Delta$ on the
  source and one on both factors.

Then the Fourier transfer factor times $\Delta(r_0)$ equals one. For
every chart scaling sequence, `TransfersTo` holds with Lie matching given
by $X,W$ and the specified group matching. The ray used to isolate the
regular coefficients can thus be chosen independently of the chart sequence.
