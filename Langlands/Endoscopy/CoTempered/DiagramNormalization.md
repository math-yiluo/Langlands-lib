# Graded normalizers

`MainDiagram.DiagramNormalizationStatement` isolates the scalar calculation in
Step 3 of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Theorem 6.5.1, pp. 115–116. The
normalization is that of §1.7, pp. 25–26. The split into two grades also
occurs in the appendix on dependence on the additive character, in the
formula for the local coefficient. Here the gamma factors are Arthur's
modified Artin factors throughout.

Let $E/F$ be given in a common closure and let $A$ be a GL block of degree
$m$ over $E$. For an L-parameter $Y$ of degree $n$ over $E$, write
$T_Y=\phi_A\otimes Y^\vee$. The grade of $T_Y$ is one. The base-field
pair used in `inducedMixed` is the actual Weil–Deligne induction of
`artinFactorPair` for $T_Y$, with the induced monodromy. The pure grade is
a common L-parameter $R$ over $F$ with spectral argument $2s$. Put
$\psi_E=\psi_F\circ\operatorname{Tr}_{E/F}$ and use self-dual measures
on both fields. The two multipliers of the raw operators are defined by

$$
a_Y(s)=\left(\lambda(w)\left(
\gamma_A(s,\operatorname{Ind}_{E/F}T_Y,\psi_F)
\gamma_A(2s,R,\psi_F)\right)^{-1}\right)^{-1}
$$

and analogously for $Z$ and $w_0$. This is $r^{-1}$ in §1.7. For each
ambient representative the supplied lists `InversionFields` retain the
fields of the inverted positive reduced roots with multiplicity. The first
list contributes $\lambda(F_a/F)$ for each entry. The second contributes
$\lambda(E_a/F)^2\lambda(F_a/F)^{-1}$ for each quadratic tower. All these
constants use the same normalized epsilon system and trace characters. The
lifts may belong to different parabolic models. Equality of the two ambient
representatives gives the same lists.

The statement asserts the pointwise factorization of these representatives

$$
a_Y(s)=C(s)\gamma_A(s,T_Y,\psi_E),\qquad
 a_Z(s)=C(s)\gamma_A(s,T_Z,\psi_E),\qquad
 C(s)=\lambda(w)^{-1}\lambda(E/F)^{mn}\gamma_A(2s,R,\psi_F).
$$

It also asserts simultaneous nonvanishing of the three factors on a punctured
neighborhood of zero. The exponent $mn$ comes from induction of the epsilon
factor. The two Euler denominators for the modified gamma are evaluated at
$s$ and $1+s$. Pointwise identities use total inversion in $\mathbb C$.
No regularity of the separate factors at zero is asserted.

This calculation applies in particular with $Y=\phi_{\psi_0}$ and
$Z=\phi_{\pi_0}$. It takes the graded model as input. It does not identify
the inverted roots of a particular group, construct its pure square or Asai
representation, or prove the adjoint decomposition and its compatibility
with the twists. The result is uniform in those choices and includes degree
zero for the pure grade. It uses no infinitesimal-parameter matching.
