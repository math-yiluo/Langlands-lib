# Global stability and support in endoscopic coordinates

`EndoscopicSupportStatement` combines the two assertions of the corollary
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.5, pp. 1213–1214, in the setting of the decomposition on
p. 1208 and the bases of X.5.4. The ambient stability data are those of
`AdelicTwist.Stability`.

For each $V,\nu,c^V$, `AdelicSpectrum.EndoscopicBasis` supplies the
forward expansions of `AdelicTraceBasesStatement` from irreducible to
standard and then to endoscopic coordinates. These are laws on all
combinations finite at each displayed compact type. The second change
is realized by a pair of orthogonal bases. The local trace factors and
their cuspidal tests must satisfy the product, pairing and projection
hypotheses of `StableTraceBasisStatement`. The structure does not assert
existence of the bases or identify them with specific local transfers.

For a semi-finite combination with coefficients $a$, `coeff` restricts
$a$ to the irreducible indices with the two prescribed labels and applies
both changes. `StableSupport` means that each index with nonzero resulting
coefficient has locally stable factors on the displayed nonzero products.

* For any such basis at any $V$ containing the ramified places of the
  data, stable support is equivalent to stability at $V$ of the projected
  trace. This assertion needs no common ramification set for the support
  of $a$.
* Suppose all constituents with nonzero coefficients are unramified off
  a common finite $W$ containing those ramified places. Suppose also that
  the local detection, multiplier and outside Hecke insertion hypotheses
  of `StablePartsStatement` hold, with insertion for every $V\supseteq W$.
  Given bases at every such $V$ and pair of labels, the semi-finite
  representation is stable if and only if all these expansions have
  stable support. Global stability here tests every allowed set of places,
  including those that omit places of $W$.
