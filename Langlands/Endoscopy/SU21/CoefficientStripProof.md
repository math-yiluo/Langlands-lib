# Proof of the coefficient on the open strip

`Langlands.Endoscopy.SU21.coefficientStrip` proves
[`CoefficientStripStatement F E TF TE`](CoefficientStrip.md) for a
quadratic extension $E/F$ of $p$-adic fields, in independent universes `u`
and `v`. The argument is the proof of Proposition 2.7.4 in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
pp. 60–62 (source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`):
uniqueness of Whittaker functionals reduces the coefficient to one scalar,
and a single test section computes that scalar. The analytic work is in the
results cited below; this file only assembles them.

Notation is that of [the statement](CoefficientStrip.md): $I(s)$ is
`induced s χ μ`, $I'(-s)$ is `induced (-s) (reflected F χ) μ`, $J$ is
`intertwine dz dy`, $\Omega$ is the iterated Whittaker integral `whittaker`
and $\Omega_u$ is `regularWhittaker ψE dz dy u`. Further
$\xi=\chi|_{F^\times}$ (`restrictChar`), $\kappa$ is `inducingChar χ μ`,
and $\lambda=\lambda(E/F,\psi)$ is `quadraticLambda TF η ψ dx`.

## 1. Results valid for every quadratic extension

These are proved for any quadratic extension $E/F$ of characteristic-zero
nonarchimedean local fields with the module topology, an arbitrary additive
character $\psi_E$ of $E$ and arbitrary additive Haar measures.

**Right translation.** `intertwine_rightN` shows
$J(\rho(n(b,c))f)=\rho(n(b,c))(Jf)$, where `rightN b c` is right
translation by $n(b,c)$. Both sides are the same integral, since
$\widetilde w^{-1}n(b',c')\,(g\,n(b,c)) = (\widetilde w^{-1}n(b',c')\,g)\,n(b,c)$
by associativity.

**Integrability on the induced space.** `whittakerIntegrable_of_mem`: if
$|\chi|=|\mu|=1$ and $\Re s>0$, every $f\in I(s)$ satisfies
`WhittakerIntegrable`. The inner integrals over the trace-zero line converge
by the first part of [`jacquet`](JacquetProof.md) (which needs only
$\Re s>-1/2$). For $\Re s>0$ its second part makes $(b,c)\mapsto f(\widetilde
w^{-1}n(b,c))$ integrable for the product measure, so
$b\mapsto\int f(\widetilde w^{-1}n(b,c))\,dc$ is integrable. Multiplying by
$\psi_E(-b)$, of absolute value one, keeps it integrable. The proof first
makes the trace-zero line second countable and locally compact: it is a
closed subspace of $E$, the zero set of the continuous trace.

**One scalar.** `exists_intertwine_scalar`: for unitary $\chi,\mu$ and
$\Re s>0$ there is $z\in\mathbb C$ such that for every $f\in I(s)$

- if $Jf$ satisfies `WhittakerIntegrable` then $\Omega(Jf)=z\,\Omega(f)$;
- for every $u$ with $\psi_E(u)\ne1$, $\Omega_u(Jf)=z\,\Omega(f)$.

[`whittakerStatement`](WhittakerProof.md) supplies a Whittaker form
$\Omega_s$ on $I(s)$ and $\Omega'$ on $I'(-s)$ (the reflected character is
again unitary). [`jacquet`](JacquetProof.md) gives, for $\Re s>0$, a linear
map $I(s)\to I'(-s)$ whose underlying function is $J$; so $J$ is additive
and homogeneous on $I(s)$ and maps it into $I'(-s)$. With the first result
above, $L(f)=\Omega'(Jf)$ is a Whittaker form on $I(s)$: it is linear, and
$L(\rho(n(b,c))f)=\Omega'(\rho(n(b,c))Jf)=\psi_E(b)L(f)$. Uniqueness in
`whittakerStatement` gives $z$ with $L=z\,\Omega_s$ on $I(s)$. The
comparison clauses of `whittakerStatement` identify $\Omega'(Jf)$ with
$\Omega(Jf)$ when $Jf$ is Whittaker integrable and with $\Omega_u(Jf)$ when
$\psi_E(u)\ne1$. They identify $\Omega_s(f)$ with $\Omega(f)$, because $f$ is
Whittaker integrable by the second result.

## 2. The value of the scalar

`coefficientStrip_of` derives `CoefficientStripStatement F E TF TE` from
[`TestEvaluationStatement F E TF TE`](TestEvaluation.md). Fix the data of
the statement and $0<\Re s<1/2$, so that $0<\Re 2s<1$.

**Nonvanishing factors.** By [`normSign`](NormSignProof.md) the norm-sign
character $\eta$ is unitary and $\lambda\ne0$. The characters $\xi$, $\xi\eta$
and $\kappa$ are unitary. [`TateRecovery.tateStrip`](../TateStripProof.md)
therefore gives $\gamma_E(s,\kappa,\psi_E)\ne0$,
$\gamma_F(2s,\xi,\psi)\ne0$ and $\gamma_F(2s,\xi\eta,\psi)\ne0$.

**Quadratic induction.** [`gammaInduction`](GammaInductionProof.md) at
$2s$ gives

$$
\lambda\,\gamma_E(2s,\xi\circ N_{E/F},\psi_E)
  =\gamma_F(2s,\xi,\psi)\,\gamma_F(2s,\xi\eta,\psi).
$$

The right side is nonzero, hence so is $\gamma_E(2s,\xi\circ N_{E/F},\psi_E)$.
The character $\rho(x)=\chi(x\bar x)$ (`normLift`) equals
$\xi\circ N_{E/F}$, where $N_{E/F}$ is `LocalClassField.localNorm`. Indeed
$x\bar x=N_{E/F}(x)$ in $E$: `NormInduction.algebraMap_norm_eq` (in
[`NormGauss`](NormGauss.md)) writes the norm as $x\,(\operatorname{Tr}x - x)$,
the definition of `NormInduction.quadConj`, and
`SU3Root.algebraMap_trace` gives $\operatorname{Tr}x = x+\bar x$.

**Test section.** [`testSection`](TestSectionProof.md) gives Schwartz–Bruhat
functions $\varphi$ on $E$ and $h$ on the trace-zero line, with
$\widehat\varphi$ supported away from zero and
$\widehat\varphi(-1)\widehat h(0)\ne0$, and a section $f_0\in I(s)$ with
open-cell values $\varphi(b)h(c)$ and
$\Omega(f_0)=\widehat\varphi(-1)\widehat h(0)\ne0$.
`TestEvaluationStatement` applies to $f_0$: $Jf_0$ is Whittaker integrable
and

$$
\Omega(Jf_0)=\frac{\gamma_F(2s,\xi,\psi)}
 {\gamma_E(s,\kappa,\psi_E)\,\gamma_E(2s,\xi\circ N_{E/F},\psi_E)}\Omega(f_0).
$$

Comparing with $\Omega(Jf_0)=z\,\Omega(f_0)$ from §1 and cancelling
$\Omega(f_0)\ne0$ determines $z$. With the quadratic induction identity,

$$
C(s)\,z=\frac{\gamma_E(s,\kappa,\psi_E)\,\gamma_F(2s,\xi\eta,\psi)\,
  \gamma_F(2s,\xi,\psi)}{\lambda\,\gamma_E(s,\kappa,\psi_E)\,
  \gamma_E(2s,\xi\circ N_{E/F},\psi_E)}=1 .
$$

So $C(s)\ne0$.

**The characterization.** Let $\psi_E(u)\ne1$ and $c\in\mathbb C$. If
$c\,\Omega_u(Jf)=\Omega(f)$ for all $f\in I(s)$, then at $f_0$ §1 turns
this into $cz\,\Omega(f_0)=\Omega(f_0)$, so $cz=1$ and
$c=c\,z\,C(s)=C(s)$. Conversely
$C(s)\,\Omega_u(Jf)=C(s)\,z\,\Omega(f)=\Omega(f)$ for every $f\in I(s)$.

## 3. The theorem

`coefficientStrip` applies `coefficientStrip_of` to
[`testEvaluation`](TestEvaluationProof.md), the proof of
`TestEvaluationStatement`.
