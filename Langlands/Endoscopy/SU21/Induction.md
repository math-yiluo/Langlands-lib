# Induction of a one-dimensional local factor

`Langlands.Endoscopy.SU21.InductionStatement` formulates the induction
calculation used in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.7 p. 25 and §2.6 p. 52, source
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The version with separate Haar measures and explicit existence of a system
of local constants is derived from the common-closure formalism.

Fix a $p$-adic field $K$. The first assertion is existence of a reciprocity
family and an epsilon assignment satisfying `NonabelianSystem.IsSystem`.
For every such pair, let $F\subset E$ be finite intermediate fields in the
chosen closure of $K$, let $\psi$ be a nontrivial unitary additive character
of $F$, and write $\psi_E=\psi\circ\operatorname{Tr}_{E/F}$. Choose additive
Haar measures $dx,dz$ on the two fields. Define `towerLambda` by
$$
  l(E/F)=\frac{\epsilon_F(1/2,\operatorname{Ind}_{E}^{F}1,\psi,dx)}
  {\epsilon_E(1/2,1,\psi_E,dz)}.
$$
The variable in the epsilon factor acts by `virtualTwist` on the Weil
class. The self-dual specialization gives the convention of §1.7.

For a quasicharacter $\chi$ of $E^\times$, `inducedGamma` uses the induced
Weil class for epsilon and the Euler factors of $\chi$ and $\chi^{-1}$
upstairs. This specifies the monomial Euler factors directly. The statement
asserts nonvanishing of $l(E/F)$ and, for every complex $s$,
$$
  \epsilon_F(s,\operatorname{Ind}_E^F\chi,\psi,dx)
  \frac{L_E(1-s,\chi^{-1})}{L_E(s,\chi)}
   =l(E/F)\,\gamma_E(s,\chi,\psi_E,dz).
$$
Both expressions use the same totalized Euler operations. The equality
makes no regularity claim at poles. For another finite intermediate field
$A\supset E$ with Haar measure $da$, the final assertion is
$l(A/F)=l(A/E)\,l(E/F)^{[A:E]}$ with the trace character and the same
intermediate measure $dz$ in both factors on the right. The exponent
comes from the dimension of the permutation representation for $A/E$.
