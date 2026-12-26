# Entire traces of height twists

`HeightHolomorphyStatement` concerns the entire extension in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, volume 1, IV.1.4 (3), p. 433. It uses the positive exponential convention of IV.1.2, p. 428. For an elliptic lift, p. 429 identifies translation by an imaginary parameter with twisting the representation. Thus an entire complex twist trace gives the required continuation for that model.

In the first assertion fix a linear real reductive group, a nonempty twisted space, a height `H` in real coordinates and an omega-representation `π`. Suppose a distribution `T` on the smooth compactly supported tests gives the integrated trace in every torsor chart for a fixed Borel measure. For every such test $f$ there is a unique entire function $F$ with the following trace and differential identities, in every chart.

$$
F(z)=\operatorname{tr}\widetilde\pi_z(f),\qquad
(dF)_z(v)=\operatorname{tr}\widetilde\pi_z(g_v),\qquad
g_v(\gamma)=\Big(\sum_i v_i H_i(\gamma)\Big)f(\gamma).
$$

The assertion includes membership of $g_v$ in the test space. The pairing is complex bilinear, and differentiability is complex Fréchet differentiability in all coordinates together. The trace predicates include integrability and the trace-class condition. A Haar hypothesis on the measure is unnecessary once the untwisted traces and distribution have been supplied.

This is a derived formulation. Moving the exponential to the test gives $T(e^{\langle z,H\rangle}f)$. In group exponential charts the continuous additive height has affine coordinates. A smooth partition on the compact support reduces differentiation to pairings on fixed chart supports. There the real parameter derivative passes through the distribution, and the pointwise derivative of the exponential is complex linear in the direction.

The second assertion specializes to any `EllipticRealization` and its `IsCharacterFamily`. Each test gives an entire function of the twist parameter. This assertion presupposes the family and concerns one chosen model. Independence of that choice and the uniform estimates of IV.1.4 (4) are separate issues.
