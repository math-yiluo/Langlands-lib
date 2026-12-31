# Kernel adjunction by translation and quotient inversion

`KernelSpectrum.packetKernelAdjunction` proves `PacketKernelAdjunction`.
The argument uses compact support of the test \(f\) in the second slot of
the original kernel. It needs only continuity of the packet \(P h\).

## Continuity of a single summand

`packet_continuous` takes the smooth component in `IsPacket` and extends
it by zero with `rationalSemistandardThetaSingle`. The Schwartz membership
property of the source Fourier data applies to this section family, using
`semistandardSpectralFiberFiniteness`. In the formula
`GlobalSynthesis.weightedSynthesis_eq_sum` all other components vanish. If
the chosen index is itself absent from the support, its component is zero
too. Hence the **weighted** summand \(P h\) belongs to a compact open level
of the Harish-Chandra Schwartz space. Bi-invariance there gives continuity.

## The group integral

Put \(c_x(y)=x^{-1}y\alpha(x)\). The admissible character is trivial on
the fixed centre. Thus `kernel_mk` evaluates the descended integrand at
a representative \(x\) as
\[
 \overline{(P h)(y)}\,\omega(x)\,f(c_x(y)).
\]
The map \(c_x\) is a homeomorphism, so \(f\circ c_x\) has compact support.
Continuity of both factors proves `inner_integrable`.

For the opposite ordering, `reversed` is the function
\[
 R(x)=\int_G\overline{f(y)}\,\omega(x)\,(P h)(c_x(y))\,dy .
\]
The integrand is jointly continuous and vanishes off the fixed compact
support of \(f\) in \(y\). Restricting to this set allows
`continuous_parametric_integral_of_continuous` to give continuity of \(R\).

In `inner_eq`, reductive unimodularity gives right invariance of the
ambient Haar measure. Left and right invariance permit replacing \(y\)
by \(c_x(y)\) in \(R(x^{-1})\). Now \(c_{x^{-1}}c_x(y)=y\) and
\(\overline{\omega(x^{-1})}=\omega(x)\) by unitarity. Conjugating the
integral therefore gives the original inner integral at the coset of \(x\).

## Passage to cosets

For \(S\) contained in the fixed centre write \(K\) for the pullback of
the original inner integral to \(S\backslash G\). With
\(e(Sx)=x^{-1}S\), define \(H(t)=\overline{K(e^{-1}(t))}\).
The identity just proved gives \(H(xS)=R(x)\), so the quotient topology
gives continuity of \(H\). This also gives continuity of \(K\).
Regularity of the compatible measure and compact support give integrability
of \(\kappa K\) for continuous compactly supported \(\kappa\).

Finally `integral_map_equiv` transports the integral over \(G/S\) with
measure \(e_*\nu\) back along \(e\). Conjugation through the integral
cancels the conjugation of \(\kappa\circ e^{-1}\) and recovers \(K\).
This last equality holds for the total Bochner integral without a
regularity assumption on the cutoff.
