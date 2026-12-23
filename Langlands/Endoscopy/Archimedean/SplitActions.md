# Split actions with a prescribed central action

`SplitActionsStatement` is a real Lie algebra consequence of the
finite-order condition on the centre in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, IV.1.1, p. 424.
The relevant split parts are those of the inducing Levis of IV.1.2,
p. 429.

Let \(P\) be a parabolic pair in a linear real reductive group. Fix an
automorphism \(\theta\) of the ambient real Lie algebra \(\mathfrak g\).
`splitActions P θ` consists of endomorphisms of the split part
\(\mathfrak a\) induced by Lie automorphisms of \(\mathfrak g\) whose
restrictions to the centre of \(\mathfrak g\) agree with \(\theta\).
In particular the automorphisms in this definition must preserve the
specified split part.

The set of these restrictions is finite. If a common positive power of
\(\theta\) fixes the centre pointwise, each restriction has a positive
power equal to the identity. The idea is that pullback permutes the
finite set of restricted weights. Knowing this permutation determines
the action up to a central discrepancy, and prescribing the central
action removes that discrepancy by reductivity.

These conclusions supply the finite set and periodicity hypotheses in
`EllipticRestrictionStatement` when the split actions there come from
such Lie automorphisms. For an application to twisted normalizers one
must identify their split actions with the restrictions of the
corresponding Lie automorphisms and check the central action.
