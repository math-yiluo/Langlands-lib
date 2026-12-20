# The SL₂ principal series at a quadratic character: whole induction and summands

The module `Langlands.Endoscopy.SL2DerivativeCount` compares, side by side, the
Jacquet module of the normalized principal series $I(\chi)$ of
$\mathrm{SL}_2(F)$ with the Jacquet modules of its two summands, for a
quadratic character $\chi$. Every result takes the two statements it uses as
explicit hypotheses:

- `Langlands.Endoscopy.SL2.BruhatJacquetStatement F` (module
  `Langlands.Endoscopy.SL2BruhatJacquet`): the Jacquet module of
  $I(\chi|\cdot|^s)$ is two-dimensional, with the two Bruhat terms;
- `Langlands.Endoscopy.SL2.QuadraticSplitStatement F` (module
  `Langlands.Endoscopy.SL2QuadraticSplit`): for $\chi\ne 1$ quadratic and odd
  residue characteristic, $I(\chi)=V\oplus W$ with $V$, $W$ irreducible and
  non-isomorphic, each with a one-dimensional Jacquet module.

The module defines the multiplicity predicate `JacquetMultiplicity` and proves
the theorems below from these hypotheses. It does not prove the two statements
themselves.

Notation: `principalSeries χ 0` is $I(\chi)$,
`Jacquet.Coinvariants ρ (unipotent F)` is the unnormalized Jacquet module
$V_N$ along the upper unipotent radical $N$, and
`borelAction ρ (upper a 0)` is the action of $\mathrm{diag}(a,a^{-1})$ on it.
`TateRecovery.absPower a 1` is $|a|$.

## Definition: `JacquetMultiplicity`

For a representation `ρ` of $\mathrm{SL}_2(F)$ on a complex vector space, a
function `e : Fˣ → ℂ` and `n : ℕ`, `JacquetMultiplicity ρ e n` says that

- the Jacquet module $V_N$ of `ρ` is finite-dimensional of dimension $n$, and
- for every $a\in F^\times$, the generalized eigenspace
  `Module.End.maxGenEigenspace` of the action of $\mathrm{diag}(a,a^{-1})$ for
  the eigenvalue $e(a)$ is all of $V_N$.

The diagonal torus is commutative, so a finite-dimensional module over it has
a composition series with one-dimensional factors, each given by a character.
The predicate says that the semisimplification of $V_N$ is $n$ copies of the
character $e$ and contains no other character. So $n$ is the multiplicity of
$e$ in the semisimplified Jacquet module.

## `JacquetLine.jacquetMultiplicity`

`JacquetLine ρ e` (module `Langlands.Endoscopy.SL2QuadraticSplit`: $V_N$ is a
line on which $\mathrm{diag}(a,a^{-1})$ acts by $e(a)$) implies
`JacquetMultiplicity ρ e 1`. Proof: $(T_a-e(a))x=0$ for every $x$, so every
vector lies in the generalized eigenspace, with exponent $1$.

## `quadratic_apply_inv`

If `χ ^ 2 = 1` then `(χ a⁻¹ : ℂ) = χ a` for every `a : Fˣ`.

Proof: evaluating `χ ^ 2 = 1` at `a` gives $\chi(a)\chi(a)=1$, so
$\chi(a^{-1})=\chi(a)^{-1}=\chi(a)$.

## `whole_jacquet`: the whole induction

Hypotheses: `hB : BruhatJacquetStatement F` and `χ ^ 2 = 1` (here $\chi=1$ is
allowed). Conclusion: the Jacquet module of $I(\chi)$ is finite-dimensional of
dimension $2$. For every $a\in F^\times$, write $T$ for the action of
$\mathrm{diag}(a,a^{-1})$ and $c=\chi(a)|a|$. Then for every $x$,

$$T(Tx-cx)=c\,(Tx-cx),$$

that is, $(T-c)^2=0$. So $c=\chi(a)|a|$ is the only eigenvalue of $T$ on the
whole two-dimensional Jacquet module.

Proof: take `ev` from `hB χ 0`. The vector $y=Tx-cx$ satisfies
$\mathrm{ev}(y)=\chi(a)|a|^{0+1}\mathrm{ev}(x)-c\,\mathrm{ev}(x)=0$. On
$\ker\mathrm{ev}$ the operator $T$ acts by $\chi(a^{-1})|a|^{1-0}$, which is
$c$ by `quadratic_apply_inv`. Hence $Ty=cy$.

## `maxGenEigenspace_eq_top_of_sq`

For an endomorphism $f$ of a complex vector space and $c\in\mathbb C$: if
$f(fx-cx)=c\,(fx-cx)$ for every $x$, then the generalized eigenspace of $f$
for $c$ is the whole space. Proof: $(f-c)^2x=0$ for every $x$.

## `whole_multiplicity`: the whole induction

Hypotheses: `hB : BruhatJacquetStatement F` and `χ ^ 2 = 1`. Conclusion:
`JacquetMultiplicity (principalSeries χ 0) e 2` with $e(a)=\chi(a)|a|$. So the
character $\chi(a)|a|$ occurs twice in the Jacquet module of the whole
induction $I(\chi)$. Proof: `whole_jacquet` and
`maxGenEigenspace_eq_top_of_sq`.

## `whole_and_summands`: side by side

Hypotheses: `hB : BruhatJacquetStatement F`, `hQ : QuadraticSplitStatement F`,
`ringChar 𝓀[F] ≠ 2`, `χ ≠ 1` and `χ ^ 2 = 1`. Write $e(a)=\chi(a)|a|$.
Conclusion:

1. `JacquetMultiplicity (principalSeries χ 0) e 2`: multiplicity $2$ for the
   whole induction;
2. there are subrepresentations `V`, `W` of $I(\chi)$ with `IsCompl V W`, both
   irreducible, with `JacquetMultiplicity V.toRepresentation e 1` and
   `JacquetMultiplicity W.toRepresentation e 1`: multiplicity $1$ for each
   summand.

Proof: part 1 is `whole_multiplicity`. Part 2 unpacks `hQ`, whose
`JacquetLine` conclusions give multiplicity one by
`JacquetLine.jacquetMultiplicity`.

## Relation to Remark C.4.6 of AGIKMS

The following explains how these theorems read in the conventions of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Definition
C.2.1 and Remark C.4.6 (pp. 176–177). The identification of parameters and
packets below is not formalized in this module.

Take $G=\mathrm{Sp}_2=\mathrm{SL}_2$ and $\rho=\chi$ on $\mathrm{GL}_1$, so
${}^c\rho^\vee\cong\rho$. The Borel subgroup has Levi factor
$\mathrm{GL}_1\times\mathrm{Sp}_0$. On $\mathrm{diag}(a,a^{-1})$ the square
root of its modulus character is $|a|$. So an unnormalized Jacquet character
$\chi(a)|a|$ is the normalized character $\chi\otimes 1$. The derivative
$D^{(1)}_\chi(\pi)=D_\chi(\pi)$ counts the copies of $\chi\otimes 1$ in the
semisimplified normalized Jacquet module, which is the number $n$ in
`JacquetMultiplicity π e n` for $e(a)=\chi(a)|a|$. By `whole_and_summands`, it is
$2\cdot 1_{\mathrm{Sp}_0}$ for the whole induction $I(\chi)$ and
$1\cdot 1_{\mathrm{Sp}_0}$ for each of the summands $V$ and $W$.

With $\phi=\chi\oplus 1\oplus\chi$, Remark C.4.6 writes
$\phi=\phi_0\oplus(\rho\oplus{}^c\rho^\vee)^{\oplus k}$ with $\phi_0=1$ and
$k=1$. The residual member $\pi_0$ is the trivial representation of
$\mathrm{Sp}_0$. The remark asserts $D^{(k)}_\rho(\pi)=2^k\pi_0=2\pi_0$ for
every tempered $\pi$ with parameter $\phi$. The comparison above gives the
value $2$ for the whole induction $I(\chi)$ and $1$ for each irreducible
summand. To read this as a counterexample to the remark, one also needs that
the $L$-packet of $\phi$ consists of the summands $V$ and $W$ (Labesse–Langlands,
*L-indistinguishability for SL(2)*, Canad. J. Math. 31 (1979)), with the
remark's normalization of $\pi_0$. This module does not formalize those
inputs.
