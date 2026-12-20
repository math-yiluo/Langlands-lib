# The two summands of the SL₂ principal series at a quadratic character

Let $F$ be a nonarchimedean local field of characteristic zero whose residue
field $\mathcal O_F/\mathfrak p_F$ (`𝓀[F]`) has odd characteristic. Let $\chi$
be a nontrivial quadratic character of $F^\times$, so $\chi\ne 1$ and $\chi^2=1$.
The normalized principal series $I(\chi)$ = `principalSeries χ 0` of
$\mathrm{SL}_2(F)$ is the one in `Langlands.Endoscopy.SL2Model`.

## Definitions

`JacquetLine ρ e` says that the unnormalized Jacquet module $V_N$ along the
upper Borel subgroup (the $N$-coinvariants, with $N$ = `unipotent F` from
`Langlands.Endoscopy.SL2BruhatJacquet`) is one-dimensional, and that
$t_a=\operatorname{diag}(a,a^{-1})$ acts on it through `borelAction` by the
scalar $e(a)$.

## The statement

`QuadraticSplitStatement F` asserts: if the residue characteristic is not
$2$, then for every quasicharacter $\chi\ne 1$ with $\chi^2=1$ there are
subrepresentations $V^+,V^-$ of $I(\chi)$ with the following properties.

* They are complementary: $V^+\oplus V^-=I(\chi)$ (`IsCompl`).
* Each is irreducible (`Representation.IsIrreducible`, simplicity of the
  lattice of subrepresentations).
* Every intertwining map $V^+\to V^-$ is zero, so they are not isomorphic.
* The Jacquet module of each is a line on which $t_a$ acts by
  $\chi(a)|a|$, where $|a|$ is `TateRecovery.absPower a 1`.

After normalization by $\delta_B^{-1/2}(t_a)=|a|^{-1}$, the normalized
Jacquet module of each $V^\pm$ is the character $\chi$ of
$\mathrm{GL}_1(F)$.

This is the classical reducibility of the unitary principal series of
$\mathrm{SL}_2$ at a nontrivial quadratic character. The two summands form
the $L$-packet of the parameter $\chi\oplus 1\oplus\chi$ into
$\mathrm{SO}_3(\mathbb C)$ (Labesse–Langlands, *L-indistinguishability for
SL(2)*, Canad. J. Math. 31 (1979)). A proof can proceed as follows.

1. `BruhatJacquetStatement` gives a two-dimensional Jacquet module with both
   Bruhat terms equal to $\chi|\cdot|$.
2. Frobenius reciprocity bounds $\dim\operatorname{End}_G I(\chi)\le 2$.
3. The regularized intertwining operator is a non-scalar endomorphism $A$.
   Conjugating by $\operatorname{diag}(a,1)$ with $\chi(a)=-1$ changes the
   sign of $A$. Hence $A^2$ is a scalar, and it is nonzero.
4. The eigenspaces of $A$ are the summands. Exactness of the Jacquet functor,
   together with reciprocity, gives one line to each summand.

## Relation to Remark C.4.6 of AGIKMS

In the conventions of Definition C.2.1 and Remark C.4.6 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, pp. 176–177, take $G=\mathrm{Sp}_2=\mathrm{SL}_2$,
$\rho=\chi$ (so $d=1$ and ${}^c\rho^\vee\cong\rho$), and $\phi=\chi\oplus 1\oplus\chi$.
Then $\phi=\phi_0\oplus(\rho\oplus\rho^\vee)^{\oplus k}$ with $\phi_0=1$ and
$k=1$, and the residual member $\pi_0$ is the trivial representation of
$\mathrm{Sp}_0$. The derivative $D_\chi^{(1)}(\pi)=D_\chi(\pi)$ counts the
copies of $\chi\otimes 1$ in the semisimplified normalized Jacquet module
along the Borel subgroup, whose Levi factor is $\mathrm{GL}_1\times\mathrm{Sp}_0$.

Under the two statements, $D^{(1)}_\chi(I(\chi))=2\cdot 1_{\mathrm{Sp}_0}$ for the
whole induction, by `BruhatJacquetStatement`, and
$D^{(1)}_\chi(V^\pm)=1\cdot 1_{\mathrm{Sp}_0}$ for each tempered member, by
`QuadraticSplitStatement`. The remark's value $m=2^k=2$ is therefore the
multiplicity of the whole induced representation, not of an irreducible
member.

This file states the result and does not prove it.
