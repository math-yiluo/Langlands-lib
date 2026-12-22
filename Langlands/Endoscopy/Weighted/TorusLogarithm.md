# Logarithms of a dual torus cocycle

For the pairing used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue* I, I.6.3(13), the connecting map of an exponential sequence
can be computed before evaluating any character. Here we derive this
calculation for a map \(p:L\to Y\) of two-term complexes. All groups,
including those of logarithms, are written multiplicatively. The result
only requires a lift of the particular cocycle through \(p\).

A `TorusLogarithm` consists of \(l_g,s\) lifting the cochain and the point
of \(z\). For a cycle \(z\) the two period cochains are
\[
b_g=\frac{g s}{s\,d l_g},\qquad
c_{g,h}=\frac{l_g\,g l_h}{l_{gh}}.
\]
The equations for \(z\) put these in \(\ker p_1\) and \(\ker p_0\),
respectively. Expanding and using equivariance of the differential gives
\[
b_{gh}=b_g\,g b_h\,d c_{g,h},\qquad
c_{gh,k}c_{g,h}=g c_{h,k}\,c_{g,hk}.
\]

The formulas are multiplicative in the lifted data. `shift` multiplies
the lift by the boundary of a logarithm, leaving both cochains unchanged.
Two lifts of the same representative differ by periods \(l'_g/l_g\)
and \(s'/s\). `diff_b` and `diff_c` compute the ratios of their two
cochains by applying the displayed formulas to these periods. These
identities supply the changes of representative for the evaluation cup.
