# Chambers on induced Levi subsystems

This is a root-theoretic construction for the centre comparison in
C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 17.18, pp. 180–181. It supplies the permutation
bases used by `RootInduction.Cuts.centers_of_adapted`.

Let `M` be the original Levi and `S` its endoscopic subsystem. Assume
`LeviDirections σ M`, a chamber `E.HasChamber` for `S`, and that each set
of roots along the interval is a Levi for the original action.
`RootInduction.Cuts.adapted` gives an integral permutation basis on every
admitted subsystem with a subfamily spanning the coroot lattice of `S`.

* `Cuts.closed` treats the initial elliptic subsystem as a root induction
  inside the larger Levi. Its twist lies in the larger Levi Weyl group by
  inclusion. Thus the larger Levi is stable under the twisted action.
  Intersecting with the kernel of the fixed dual point preserves both
  reflection closure and stability, as does each subsequent elliptic step.
* `Cuts.chamber` uses `Cuts.inter` to identify `S` with the intersection
  of that subsystem and `M`. By `RootInduction.fixed_cut`, the original
  invariant integral cut `z` for `M` remains fixed under the twist.
* `CorootChamber.of_directions` adds the chamber direction `y` for `S` to
  `n z` for an integer `n` larger than every absolute value of `y` on a
  root. On the admitted subsystem this gives a regular direction with
  the sign of `z` away from its zero set. Polarization of the flipped
  datum takes both forms to forms on coroots, preserving signs and zeros
  by the positive root-length formula. This produces the chamber and its
  distinguished face. `CorootChamber.exists_adapted` then supplies the
  simultaneous basis.
