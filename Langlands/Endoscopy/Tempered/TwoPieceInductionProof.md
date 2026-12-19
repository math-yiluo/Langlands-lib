# Proof of the two-coset restriction formula

`Langlands.Endoscopy.Tempered.twoPieceInduction` proves
`TwoPieceInductionStatement`, the smooth induction calculation for the
parabolic convention of AGIKMS, arXiv:2410.13504v3, pp. 17–18, used with
Remark D.2.2, p. 182.

**The map $j$.** The proof extends a section $f$ of $I_H$ by its values on
$H$ and by zero off $H$. Since $P$ lies in $H$, left multiplication by $P$
preserves both $H$ and its complement. On $H$ covariance is that of the
original section with the pulled-back inducing action. On the complement
it follows from linearity of $\sigma(p)$. A single open right stabilizer
of $f$ in $H$ maps to an open subgroup of $G$, since $H$ is open. This
same subgroup fixes the extended section everywhere, because right
multiplication by elements of $H$ also preserves $H$ and its complement.
Thus `Langlands.Induction.smoothFunctionOf` gives an actual smooth induced
vector. Evaluation on the two pieces proves linearity and equivariance
for right translation by $H$. The two clauses of `ExtendsInductionByZero`
hold by construction.

**The two inverse identities.** This part uses only that $j$ extends by
zero. Write $\mathrm{put}$ and $\mathrm{get}$ for the two maps of
`RecoversSections`. For $h\in H$, $h\epsilon$ is outside $H$. Consequently the values
of $jf_0+I_G(\epsilon)jf_1$ at $h$ and $h\epsilon$ are $f_0(h)$ and
$f_1(h)$, since $\epsilon^2=1$. This is the identity $\mathrm{get}\circ
\mathrm{put}=\mathrm{id}$. For the other order, applying the left coset
cover to $x^{-1}$ shows $x\epsilon\in H$ whenever $x\notin H$. At a point
$x\in H$ the section $j(RF)+I_G(\epsilon)j(R(I_G(\epsilon)F))$ takes the
value $F(x)$ from its first summand. At $x\notin H$ it takes the value
$F(x\epsilon\epsilon)=F(x)$ from its second summand. Hence it equals $F$,
which is the identity $\mathrm{put}\circ\mathrm{get}=\mathrm{id}$.
