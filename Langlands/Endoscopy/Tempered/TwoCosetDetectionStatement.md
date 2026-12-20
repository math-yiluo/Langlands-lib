# The operator on two parabolic cosets

`TwoCosetDetectionStatement` treats the case of Remark D.2.2 in which the parabolic $Q$ of the orthogonal group $G$ lies in $H=G^\circ$. It concerns the operator side of the weak comparison. It is a derived application of the section decomposition in `TwoPieceInductionStatement` and the trace calculation of `CliffordRestrictionStatement`.

Take a `TablePlace` with even orthogonal ambient row and a lift represented in $H$. The data `TwoCoset` include an involution $\epsilon$ outside $H$ with $G=H\sqcup\epsilon H$, and $h\epsilon=\epsilon c(h)$ for the given automorphism $c$. The Haar measure on $H$ is the restriction of the ambient one and is preserved by $c$. Use $E$ for zero extension and $f^{\rm av}=(f+f\circ c^{-1})/2$.

For every residual occurrence $b$, include the half modulus before restricting the inducing representation. Let $Y_b$ be its smooth induction inside $H$, and $T_b$ a self-intertwiner on $Y_b$. `OnSections` asks that for any inclusion $j$ by zero extension, the normalized operator on $jF$ vanishes outside $H$. At $h\in H$, applying the table's paired Levi equivalence to that operator's output must give $(T_bF)(h)$. These are identities of sections, before taking traces.

Assume admissibility and finite irreducible splittings of the $Y_b$. Take $U,\chi$ preserved by $c$ with a single occurrence $b_0$ carrying a Whittaker line, and no nonzero functionals at the other indices. Require surjectivity of the full paired self-map for $b_0$. Then for all tests on $H$,

$$
 R.value(p,z,E f^{\rm av})= R.value(p,z,E f)
 =\sum_b \operatorname{tr}(Y_b(f^{\rm av}) T_b).
$$

In particular the trace of the two pieces compensates for the ambient factor $1/2$. Some test fixed by averaging gives a nonzero value. The statement leaves the pairing scalar undetermined and requires the section and Whittaker hypotheses for the specified data.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Remarks 1.6.2 and D.2.2, pp. 22–23 and 182, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
