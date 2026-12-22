# Central translation of an auxiliary unit evaluation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.2, p. 301, integrate the stable form on central translates
of a lift against the inverse central character. Section II.4.3, p. 303,
uses these auxiliary spaces for the induced endoscopic groups. This
module describes the ordinary integrals inside that construction in the
case of normalized translation on a matching row.

`LeftCovariant` expresses compatibility of the ordinary form with pullback
of a locally constant compactly supported test by \(x\mapsto zx\).
For central \(z\), the translate of the conjugate of \(\delta\) by \(g\)
is the conjugate of \(z\delta\) by \(g\). In particular the same subgroup
of the centralizer is admissible at \(z\delta\).
`IsUnitEvaluation.central` applies the original evaluation to the pulled
back test. Left translation has inverse translation by \(z^{-1}\) and
both are continuous, so this test has the required regularity and
support. The two integrands agree on each representative of the left
quotient. Both quotient measures, their Haar frames, the discriminant
and the weight are retained. The scalar for the new presentation is the
unit integral at the new point and can differ from the original value.

`CentralAction` assumes covariance on an orbital evaluation and requires
that the factor of the permutation of orbital indices be one at that
index. Its `evaluation` lemma then gives the presentation at the
translated index. This normalization is a restriction on the choice of
orbital coordinates. It leaves the character in the central average
unchanged.

`AuxiliaryArgument.CentralLift` uses the central subgroup and the topology
of `AuxiliaryHeight`. It supplies ordinary integral presentations only for
the original row. Representatives of the auxiliary invariants in a
geometric overgroup respect translation up to conjugacy. The projection
homomorphism kills the central subgroup, so the projected classes are
constant under translation. `CentralLift.projection` combines this
calculation with `CentralAction.evaluation` to construct the full
`AuxiliaryArgument.Projection` of `AuxiliarySupport`. The support
exclusion for noncompact parameters therefore applies with these data.
