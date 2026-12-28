# Reconstructing the determinant action from one row

This criterion combines the restriction of the pairing in [AGIKMS, Remark 1.6.2 (1), pp. 22–23](https://arxiv.org/abs/2410.13504v3), with the determinant coefficient argument of [GeneratorAction](../Tempered/GeneratorAction.md) and the [formula for repeated labels](FiberGenerators.md). It concerns a packet with pairings constant on each label and assumes a determinant twist on the ambient spectrum. Existence of twist partners in the packet is a conclusion.

Write $D$ for the determinant in additive notation and $d$ for the twist. `ConnectedAgreement` says that when $\pi_k=d\pi_j$, the characters of $k$ and $j$ agree on representatives in $\ker D$. This is a condition only on pairs present in the packet. `Covers P s` asks that every nonzero value of $D$ equal $D(s)$. Thus one chooses any odd sign when possible, and otherwise any sign, for example zero.

Assume linear independence of the full distribution characters and the ability to split tests by component. For any such $s$, `action_iff_row` characterizes existence of the packet action by `ConnectedAgreement` and the single row of trace identities

$$
  \Theta_{L,s+s_\psi}(f)=0\qquad
  (f\text{ supported on component }D(s)+1).
$$

The row here allows every test on that component. The shift cancels the Arthur element in the packet weights. In the forward direction the action gives the trace identity by the determinant sign rule, and constancy on labels compares any given partner with the one chosen by the action.

For the reverse direction, write $v_s(\pi)$ for the sum of character values at $s$ over occurrences labelled $\pi$. Splitting each test in two and applying the twist trace formula gives the eigenvector equation on realized distributions. Linear independence then gives

$$
  v_s(d\pi)=(-1)^{D(s)}v_s(\pi).
$$

`norm_packetVector` proves $|v_s(\pi)|=m(\pi)$, using constancy on each label and the unit norm of finite character values. For a missing label the sum and multiplicity both vanish. Taking norms therefore gives equality of the two multiplicities. On each occurring label one can cancel this positive multiplicity to obtain the required pairing ratio at $s$. For any $x$ with nonzero determinant, $x+s$ belongs to the determinant kernel. Agreement there and the ratio at $s$ give the ratio at $x$. This proves `FiberTransport`, whose equal-cardinality bijections produce the packet permutation. The argument requires no multiplicity-one hypothesis.
