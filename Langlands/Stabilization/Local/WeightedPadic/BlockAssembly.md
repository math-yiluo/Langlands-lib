# Assembling regular weights on the compact picture

`BlockAssemblyStatement` is an internal reduction of `BlockExistenceStatement`.
Its three hypotheses separate the two analytic issues in the weighted
operator from rational continuation of the individual standard integrals.
The geometric data and the height lattice are unchanged.

* `StandardIntertwiningStatement` supplies rational continuation on fixed
  spaces, used here in coordinate universe zero. Its integrals and relative
  support condition enter through `RationalChambers.StandardPair`.
* `ChamberWallStatement` asks for the wall part of `RegularWeight.RegularData`.
  At each common regular parameter there is a neighborhood of the auxiliary
  origin on which, along each adjacent wall, a fixed left equivalence relates
  the forward maps and a fixed right unit relates the reverse-forward
  products. The factors may depend on the parameter and the wall.
* `UnitaryWeightStatement` asks for removal of poles point by point. Assume
  the regular chamber family conditions on the common open dense set \(S\).
  For each torus point \(t\), possibly outside \(S\), there must be Laurent
  polynomials \(p,q\), operator and scalar valued respectively, with
  \(q(t)\ne 0\) and \(p(s)=q(s)W(s)\) for **all** \(s\in S\). Here \(W\)
  is `RegularWeight.weight`, using the half shift in the chamber operator.
  This is an identity after clearing the denominator. The denominator may
  vary with \(t\).

The last two hypotheses apply to `RationalChambers.HasStandardPairs`. It
collects the fixed space, regular set and operator conditions in
`RationalChambers.IsWeightBlock` and leaves the proposed Laurent presentation
of the weight unrestricted. In particular it does not presuppose regularity
of the weight. The conclusion requires a block with a single presentation
whose scalar denominator is nowhere zero on the unitary torus, for every
open level inside the common compact subgroup.

The mathematical motivation is Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §2.7, p. 39, which gives the operator family and
states its regularity for unitary data. The precise wall factors and the
Laurent identity on the common regular set are internal formulations of
inputs for the fixed-space problem. The reduction is conditional on both.
