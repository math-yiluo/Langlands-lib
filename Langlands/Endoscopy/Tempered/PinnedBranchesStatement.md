# The exterior Whittaker equation in the two residual cases

`PinnedBranchesStatement` combines the two ways of computing the
Whittaker space of an exterior induction. Its conclusions are the
alternative `S.Exterior ∨ S.ExteriorCell` in `TablePlace.CommonRows`
and the resulting `P.OuterData`. These supply the normalization and
multiplicity inputs for the outer action. The statement leaves the
finite rows of `CommonRows` and the ordinary branch separate.

The implication is derived for the application of Theorem 1.8.1(1)
on p. 27 in Appendix D.2, pp. 181–182 of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3. The distinction between one or two independent
forms on an irreducible full orthogonal representation comes from
Lemma 2.1.1(b) on p. 34. The comparison with the conjugated parabolic
uses the normalization of §2.6, (S1′) on p. 51. The particular division
into hypotheses on the full and connected cells is internal to
`InducedWhittaker.Branch` and `SignedSource.ExteriorCell`.

Use one signed source, one splitting, and `ExteriorDatum` at the
component of the chosen normalizer element plus the Arthur element.
Use its representative $\delta$ and Whittaker datum $(U,\chi)$ in
every comparison. For each inducing class with nonzero Whittaker
space, assume a generic realization and the specified shifted lift
with `PinnedExterior` on the inducing functionals. This retains the
analytic hypotheses on the family of normalized operators.

* In positive residual degree assume `ConnectedLines`, the full open
  cell hypotheses and smoothness for the projection on the full
  parabolic. `PinnedExteriorStatement` accounts for both residual
  dimensions together, even when they occur in the same representation.
* At residual split $O(0)$ assume `TrivialEndpoint`, nonemptiness
  of the residual packet, containment of the parabolic in the identity
  component, the connected cell hypotheses and smoothness for the
  connected projection. The trivial point group and multiplicity
  freeness force one residual occurrence with one Whittaker line.
  The second copy comes from translating the connected induction
  across the two cosets of the ambient group.

The cell geometry, the splitting, the detector and the comparison for
the specified lift are inputs. The implication does not assert their
existence for a given classical group.
