# Conjugate self-duality and the gamma quotient on local GL parameters

`ConjugatePairing` implements the isomorphism of $\varphi$ with the dual of
its Weil conjugate in the sense of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §1.5. The conjugation $c$ is a supplied automorphism
of the fixing subgroup, allowing the identity in the self-dual case. The
pairing is complex bilinear on the lifted coordinate space and induces an
isomorphism with its algebraic dual. Its invariance reads

$$
B(\varphi(w,d)x,\varphi(c(w),d)y)=B(x,y).
$$

There is no parity restriction. To pass to Weil–Deligne pairs, first move
the second action across by inversion. On the upper unipotent this changes
$z$ to $-z$. Differentiating at zero gives $B(Nx,y)=-B(x,Ny)$.
`hasDerivAt_root_linear` justifies differentiation against each of these
linear functionals on matrices by expansion in matrix units.

If $c$ preserves the norm character it preserves the norm diagonal.
Consequently the pairing intertwines the geometric action with the
conjugate dual action. The derivative identity supplies the monodromy
condition. Evaluation into the double dual commutes with monodromy because
the two minus signs cancel. `ConjugatePairing.toFactorEquiv` combines
these identifications for `artinFactorPair`.

`parameterGamma` evaluates `modifiedGamma` on this pair. Under the
isomorphism of the Artin infinitesimal parameters in Lemma 1.7.3,
`artinFactorWeilEquiv` supplies the remaining Weil equivalence. Applying
`modifiedGamma_sign` yields `parameterGamma_sign`, an extension of the
quotient across zero with value $1$ or $-1$. This is conditional on
`WDCorrectionSubquotientStatement`, `GammaSignStatement`, and a supplied
epsilon system with its reciprocity, character and measure data. It does
not assert the existence of the system.
