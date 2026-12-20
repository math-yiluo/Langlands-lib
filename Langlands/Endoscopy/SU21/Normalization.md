# The Weyl constant for restriction of scalars of SU(2,1)

`Langlands.Endoscopy.SU21.NormalizationStatement` gives the rank-one
comparison for the nonsplit root. Its sources are Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.7 p. 25, §2.6
pp. 49–54 (S1), (S1′), (S2′) and §2.7 pp. 60–62, source
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The uniqueness criterion and the explicit quadratic discrepancy below
are derived forms of the comparison. The discussion of restriction of
scalars on p. 52 starts with a split group. Here the Weyl factor is that
of a multipliable root.

Work with $A\subseteq F\subset E$ finite intermediate fields in a common
closure of a $p$-adic field $K$, where $[E:F]=2$. Use any system of
local constants satisfying `NonabelianSystem.IsSystem`. Fix a nontrivial
unitary additive character $\psi$ of $A$ and write $\psi_F,\psi_E$ for
its successive trace pullbacks. Choose the corresponding self-dual
measures on $A,F,E$ and the self-dual measure on the trace-zero line
for the pairing of `LineSelfDual` over $F$. Under restriction of scalars
the group of $A$-points is represented directly by the same matrix group
over $F$, with this Whittaker character and these measures.

Take unitary $\chi$ on $E^\times$, unitary $\mu$ on the norm-one group,
and the norm sign $\eta$ of $E/F$. Put $\xi=\chi|_{F^\times}$ and
$\kappa(x)=\chi(x)\mu(x/\bar x)^{-1}$. The factor `coefficientFactor`
for the original character is
$$
 C(s)=\lambda(E/F,\psi_F)^{-1}
      \gamma_E(s,\kappa,\psi_E)\gamma_F(2s,\xi\eta,\psi_F),
$$
with the quadratic lambda given by the central epsilon value of $\eta$.
The statement requires `IsLocalCoefficient` for $C$, using the relation
$\Omega=C\,(\Omega'\circ J)$ as meromorphic germs. By multiplying the
three signed simple lifts, `w_negative_pinned` proves that reversing
both absolute simple root signs leaves the representative `w` unchanged.

For $\phi=\psi$ or $\bar\psi=\psi(-\,\cdot)$ define
$$
 W(\phi)=\lambda(E/A,\phi)^2/\lambda(F/A,\phi),\qquad
 P(\phi,s)=\gamma_A(s,\operatorname{Ind}_{W_E}^{W_A}\kappa,\phi)
           \gamma_A(2s,\operatorname{Ind}_{W_F}^{W_A}(\xi\eta),\phi).
$$
Here `weylLambda` uses `towerLambda` with the chosen measures and
`inducedProduct` uses `inducedGamma`, with Euler factors on the inducing
fields and epsilon factors of the induced classes. The assertions are
$W(\phi)\ne 0$, $W(\phi)^{-1}P(\phi,s)=C(s)$ for every $s$ using the
Lean expressions, and the equivalence
$$
 L^{-1}P(\phi,\cdot)\text{ satisfies the original local coefficient equation}
 \quad\Longleftrightarrow\quad L=W(\phi).
$$
The left side uses the full `IsLocalCoefficient` predicate. The scalar
identities use totalized division, while the functional equation uses
punctured neighborhoods at poles.

The tower law gives the origin of the inverse in $C$. The two induction
factors divided by $W(\phi)$ yield $\lambda(F/A,\phi)^2/\lambda(E/A,\phi)$,
the reciprocal of the quadratic constant over $F$. Changing the sign in
all factors cancels since $\kappa(-1)\xi(-1)=1$ and the remaining
$\eta(-1)$ occurs in both numerator and denominator. The final assertions
record what happens with the mixed convention (S2′),
$$
 W(\psi)^{-1}P(\bar\psi,s)=\frac{W(\bar\psi)}{W(\psi)} C(s),\qquad
 \frac{W(\bar\psi)}{W(\psi)}=\nu(-1)\quad\text{if }[F:A]=2,
$$
where $\nu$ is the norm sign of $F/A$. The first identity allows any
finite $F/A$.
