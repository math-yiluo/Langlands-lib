# Removing the scalar on the other orthogonal component

`OuterRemovalStatement` is a conditional variant of the coefficient argument
in AGIKMS, Appendix D.4. Remark D.2.2 restricts the even orthogonal
application of Theorem D.2.1 to the connected case. The additional
twisted detection and normalization assumptions here are essential to the
argument on the other component.

For a `TablePlace` write $s=p(z)+s_\psi$, using the component of the
specified word. `TablePlace.OuterData` requires an even orthogonal group
and $s$ outside the plus subgroup. It assumes a finite splitting of each
induced representation, with the constituent labels and occurrence
correspondence of `Presentation.Counts`. It also requires the following
data for one involution $\epsilon$ outside the identity component and one
pair $(U,\chi)$.

* `DetectsOuterGeneric` supplies a linear combination of supported matching
  tests whose endoscopic value is one. On each full packet occurrence
  the ordinary trace of this combination gives the action of $\epsilon$
  by precomposition on Whittaker functionals, with value zero when the
  space vanishes.
* Each full packet occurrence has Whittaker dimension at most one.
* For each inducing class $c$, every Whittaker functional on the induction
  $I_c$ satisfies $\ell(T_c I_c(\epsilon)y)=\ell(y)$, with $T_c$ the
  paired self-map of the word. The sum of Whittaker dimensions of the
  inductions over **occurrences** of the residual packet is two.

The operator value uses the group Haar measure and the index factor
$[G:G^\circ]^{-1}$ in `Operators.value`. It is nonzero on some supported
test admitting a match. If the endoscopic value is $e$ times this
operator value on all supported matches, then $e=1$ and
`InducedLabels.Supported` holds. The hypotheses do not assign the target
packet pairing to an induced summand. Constructing the twisted tests,
proving the functional identity and counting the dimensions remain
separate local questions.

The conventions and the connected calculation are from Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
pp. 22–23, 181–182 and 188–189. This variant uses the outer detection
condition of `OuterPairingStatement` and the trace calculation of
`PinnedTraceStatement`.
