# The split approximate identity on smooth compact sections

The normalized split kernel commutes with compact left translations and
its values have the right Levi covariance. The translation commutation gives
right smoothness and commutation with all left word derivatives. Thus
`coverSplitSmoothApproximateIdentity` acts linearly on the smooth compact
sections.

`exists_coverSplitSmoothApproximateIdentity_bounds` uses an ambient-regular
minimal parabolic pair in a finite central cover. The inducing representation
of the lifted Levi is continuous, unitary, irreducible, and finite-dimensional.
The lifted maximal compact is compact and carries a left and right Haar
measure. The compact Levi intersection carries a left and right invariant
Borel probability measure. The seed is continuous and has nonzero value at
the identity.

For a fixed compact parameter set and compact Lie algebra basis, the theorem
chooses localization powers \(J,N\), with \(N>0\), and uniform constants. The
mass of the opposite density of power \(N\) is positive, and the normalizing
scalar evaluated on the seed localized to power \(J\), with mass power \(N\),
has norm bounded below on the parameter set. Both claims are independent of
the choice of an induced section.
`exists_coverSplitSmoothApproximateIdentity_bounds_with_lower_bound`
additionally allows a prescribed lower bound for \(N\). For example, \(N\)
can be chosen above the threshold for holomorphy of the opposite-chart mass.

At each parameter in the set, take a smooth induced section whose compact
restriction is the seed localized to power \(J+N\). For the normalized kernel
\(T_s\) formed with this section and the seed localized to power \(J\), the
transfer from the supremum-norm estimates gives
\[
q_m(T_su)\le Bq_m(u),\qquad
q_m(T_su-u)\le C e^{-s\delta}q_{m+1}(u)\quad(s\ge0).
\]
The constants are uniform in the parameter and in the seminorm order. The
wordwise transfer with loss of one derivative is internal to the finite-cover
construction. Bernstein and Krötz develop Dirac localization estimates in
§12.1.4, Theorems 12.2–12.3 (pp. 57–60), and use a Neumann correction in the
proof of Theorem 12.8 in §12.1.5 (pp. 63–64).
[Smooth Fréchet Globalizations of Harish-Chandra Modules, arXiv v3](https://arxiv.org/abs/0812.1684v3)
