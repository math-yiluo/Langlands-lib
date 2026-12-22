# Tate-normalized elliptic transfer over a p-adic field

Let $F$ be a p-adic field with its canonical topology, $E=F(\eta)$
with $\eta^2=d$ nonsquare, $T=E^1$ and $G=\mathrm{SL}_2(F)$.
For a continuous nontrivial unitary additive character $\psi$ of $F$,
`padicLambda d ψ` evaluates the [quadratic λ-factor](TateLambda.md) at
`Correspondence.localSelfDualHaar`. This regular additive Haar measure
is uniquely determined by Fourier inversion. `padicLambda_eq` allows
any self-dual witness. The square is $\kappa(-1)$, where $\kappa$ is
the character of $F^\times/N(E^\times)$ with nontrivial sign.

`padicTransfer d ψ μ dt t` specializes [nonarchimedean transfer](NonarchimedeanTransfer.md)
to this λ-factor. For group and torus Haar measures $\mu,dt$ and a
pinning parameter $t\in F^\times$, it gives a complex linear map
$C_c^\infty(G)\to C^\infty(T)$ with inversion-invariant output. On
regular $w=a+b\eta$, its value is
$$
 \kappa(t)\lambda(\psi)\kappa(b)\sqrt{|4db^2|}\,(O_0(f)-O_1(f)),
$$
with residue-normalized absolute value and compatible left quotient
measures. The first representative is `embed d w` and the second is
`scaled w u` for any nonnorm $u$. `exists_padicTransfer` supplies such
a choice and a compatible family for all tests. For every such family,
`transfers_iff_eq_padicTransfer` characterizes the output among torus
Schwartz–Bruhat functions. The corresponding equivalences for
`TransfersRoot` and `TransfersAuxiliary` characterize the same function
through its genuine and auxiliary lifts. They follow from the [regular
transfer equations](Transfer.md) and the square identity. The auxiliary
equivalence assumes `IsChi d χ` and the stated cancellation condition
on the parameter and $\theta$, with arbitrary auxiliary character $\rho$.

For $c\in F^\times$ and $\psi_c(x)=\psi(cx)$, the self-dual measure
scales by $|c|^{1/2}$. Its uniqueness and `tateLambda_scale` give the
factor $\kappa(c)$. `padicTransfer_scale` and `padicTransfer_scale_eq`
then give equalities of linear maps
$$
 \mathcal T_{\psi_c,t}=\kappa(c)\mathcal T_{\psi,t}=\mathcal T_{\psi,ct}.
$$
The proof expands the regular formula and uses density and continuity
to obtain the equalities also at $1$ and $-1$.

Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
pp. 58–59, equation (2.5.1) and the following discussion (PDF pp. 71–72),
uses $\kappa((w-\bar w)/\eta)=\kappa(2b)$. `padicTransfer_lecture`
recovers this coefficient with $t=2$ by `lectureFactor_eq` and the
orbital difference equation. The choice $t=1$ uses the $\kappa(b)$
coefficient of Example 3.37, pp. 74–75 (PDF pp. 87–88). The comparison
concerns the geometric transfer and its character dependence.
