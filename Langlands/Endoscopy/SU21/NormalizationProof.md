# Proof of the Weyl constant for restriction of scalars of SU(2,1)

The module `Langlands.Endoscopy.SU21.NormalizationProof` proves
`Langlands.Endoscopy.SU21.normalization : NormalizationStatement K` for every
$p$-adic field $K$, in the universe of $K$. The statement, its notation and its
sources (Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.7 p. 25, §2.6 pp. 49–54 and §2.7 pp. 60–62) are on the page of
`Langlands.Endoscopy.SU21.Normalization`.

The proof has two steps. `normalization_of` derives `NormalizationStatement K`
from `QuadraticConstantStatement K`, the identification of the quadratic
induction constant $\lambda(E/F,\psi)$ with the central epsilon value
$\epsilon_F(1/2,\eta,\psi,dx)$ (`quadraticLambda`) for self-dual measures.
`normalization` supplies that hypothesis by
`Langlands.Endoscopy.SU21.quadraticConstant` from
`Langlands.Endoscopy.SU21.QuadraticConstantProof`.

## Notation

Fix a system $(e,\epsilon)$ satisfying `NonabelianSystem.IsSystem`, fields
$A\subseteq F\subset E$ with $[E:F]=2$, the character $\psi$ of $A$, its trace
pullbacks $\psi_F,\psi_E$, the self-dual measures $da,dx,dz$, the characters
$\chi,\mu,\eta$, and $\xi=\chi|_{F^\times}$, $\kappa(x)=\chi(x)\mu(x/\bar x)^{-1}$,
as in the statement. Write $\bar\psi=\psi(-\,\cdot)$ (`ψ.scale (-1)`),
$l(\cdot/\cdot,\phi)$ for `towerLambda` with the chosen measures, and $\gamma$
for `TateRecovery.tateGamma`.

## The results used

- `inductionStatement K` (module `InductionProof`): for each system, $l(E/F,\phi)\ne0$;
  the induction formula
  $\gamma_A(s,\operatorname{Ind}_{W_E}^{W_A}\chi,\phi)=l(E/A,\phi)\,\gamma_E(s,\chi,\phi_E)$,
  which is how `inducedGamma` is rewritten; and the tower law
  $l(E/A)=l(E/F)\,l(F/A)^{[E:F]}$.
- `coefficientStatement` (module `CoefficientProof`): $C$ satisfies
  `IsLocalCoefficient`, and every function satisfying the same local
  coefficient equation agrees with $C$ on a punctured neighbourhood of every
  point.
- `coefficientStrip`: $C(s)\ne0$ for $0<\operatorname{Re}s<1/2$.
- `traceCharacter_trans`: the trace pullback through $A\subseteq F\subset E$
  is the composite of the two pullbacks.
- `GenericIntertwining.trace_oppositeCharacter`: the trace pullback of
  $\bar\phi$ is the pullback of $\phi$ composed with $x\mapsto-x$; and
  `GenericIntertwining.selfDual_neg`: a measure self-dual for $\phi$ is
  self-dual for $\bar\phi$.
- `quadraticLambda_spec` (module `NormSignProof`): for a quadratic character
  $\eta$ and a self-dual measure, $\epsilon_F(1/2,\eta,\psi,dx)\ne0$, its square
  is $\eta(-1)$, and replacing $\psi$ by $\bar\psi$ multiplies it by $\eta(-1)$.
- `TateRecovery.tateGamma_scale`: replacing $(\psi,\mu)$ by
  $(\psi(a\,\cdot),|a|^{1/2}\mu)$ multiplies $\gamma(s,\chi,\psi,\mu)$ by
  $\chi(a)|a|^{s-1/2}$.

## Auxiliary lemmas

In the namespace `NormalizationProof`:

- `eq_of_eventuallyEq`: if $C$ does not vanish on the strip
  $0<\operatorname{Re}s<1/2$ and $L^{-1}W\,C(s)=C(s)$ on a punctured
  neighbourhood of $1/4$, then $L=W$. A point of that neighbourhood inside the
  strip gives $L^{-1}W=1$, which forces $L\ne0$ and $L=W$.
- `normalizedAbsUnits_neg_one`, `scaledHaar_neg_one`: $|-1|=1$, because
  $2\operatorname{ord}(-1)=\operatorname{ord}(1)=0$, so the scaled measure at
  $a=-1$ is the original one.
- `tateGamma_neg_one`: hence `tateGamma_scale` at $a=-1$ with
  `TestEvaluationProof.absPower_neg_one` gives
  $\gamma(s,\chi,\bar\psi,\mu)=\chi(-1)\,\gamma(s,\chi,\psi,\mu)$ with the same
  measure.
- `neg_algebra` and `ratio_algebra`: the scalar identities used in the last two
  steps below.

## A formula for every additive character

For an arbitrary character $\phi$ of $A$ (the statement `hgen` inside the
proof), with $\phi_F,\phi_E$ its pullbacks and the measures $da,dx,dz$:

1. $l(E/F,\phi_F)\ne0$ and $l(F/A,\phi)\ne0$ by the induction statement.
2. The tower law with $[E:F]=2$ (`Algebra.IsQuadraticExtension.finrank_eq_two`)
   gives $l(E/A,\phi)=l(E/F,\phi_F)\,l(F/A,\phi)^2$, so
   $$W(\phi)=\bigl(l(E/F,\phi_F)\,l(F/A,\phi)^2\bigr)^2/l(F/A,\phi).$$
3. The induction formula for $A\subset E$ and for $A\subseteq F$ rewrites
   $P(\phi,s)$ as
   $l(E/A,\phi)\gamma_E(s,\kappa,\phi_E)\cdot l(F/A,\phi)\gamma_F(2s,\xi\eta,\phi_F)$,
   where $\phi_E$ is identified by `traceCharacter_trans`. Substituting the tower
   law and clearing the nonzero constants gives
   $$W(\phi)^{-1}P(\phi,s)=l(E/F,\phi_F)^{-1}\,\gamma_E(s,\kappa,\phi_E)\,
     \gamma_F(2s,\xi\eta,\phi_F).$$

In particular $W(\phi)\ne0$ for every $\phi$.

## The two consistent signs

For $\phi=\psi$, `QuadraticConstantStatement` for $E/F$ with $\psi_F$, $dx$, $dz$
gives $l(E/F,\psi_F)=\epsilon_F(1/2,\eta,\psi_F,dx)$, and the formula above is
literally `coefficientFactor`, so $W(\psi)^{-1}P(\psi,s)=C(s)$.

For $\phi=\bar\psi$, the pullbacks are $\bar\psi_F$ and $\bar\psi_E$, and
$dx,dz$ remain self-dual for them. `QuadraticConstantStatement` and
`quadraticLambda_spec` give
$l(E/F,\bar\psi_F)=\eta(-1)\,\epsilon_F(1/2,\eta,\psi_F,dx)$, and
`tateGamma_neg_one` gives
$\gamma_E(s,\kappa,\bar\psi_E)=\kappa(-1)\gamma_E(s,\kappa,\psi_E)$ and
$\gamma_F(2s,\xi\eta,\bar\psi_F)=\xi(-1)\eta(-1)\gamma_F(2s,\xi\eta,\psi_F)$.
Since $\mu(x/\bar x)=1$ for $x\in F^\times$, the restriction of $\kappa$ to
$F^\times$ is $\xi$ (`TestEvaluationProof.restrictChar_inducingChar`), so
$\kappa(-1)\xi(-1)=\xi(-1)^2=1$. The factors $\eta(-1)$ cancel
(`neg_algebra`), and again $W(\bar\psi)^{-1}P(\bar\psi,s)=C(s)$.

## Uniqueness

Let $\phi\in\{\psi,\bar\psi\}$, so that $P(\phi,s)=W(\phi)\,C(s)$ for all $s$.
If $L=W(\phi)$, then $L^{-1}P(\phi,\cdot)=C$, which satisfies the local
coefficient equation by `coefficientStatement`. Conversely, if
$L^{-1}P(\phi,\cdot)$ satisfies it, the uniqueness part of
`coefficientStatement` at the point $1/4$ makes
$L^{-1}W(\phi)\,C(s)=C(s)$ on a punctured neighbourhood of $1/4$, and
`eq_of_eventuallyEq` with `coefficientStrip` gives $L=W(\phi)$.

## The mixed sign

From $P(\bar\psi,s)=W(\bar\psi)C(s)$ the identity
$W(\psi)^{-1}P(\bar\psi,s)=\bigl(W(\bar\psi)/W(\psi)\bigr)C(s)$ is a
rearrangement in totalized division, for any finite $F/A$.

If $[F:A]=2$ with norm sign $\nu$, `QuadraticConstantStatement` for $F/A$ and
`quadraticLambda_spec` give $l(F/A,\psi)=b$ and $l(F/A,\bar\psi)=\nu(-1)b$ with
$b=\epsilon_A(1/2,\nu,\psi,da)\ne0$; likewise $l(E/F,\psi_F)=a\ne0$ and
$l(E/F,\bar\psi_F)=\eta(-1)a$. Inserting these into the formula for $W$,
$$\frac{W(\bar\psi)}{W(\psi)}
 =\frac{(\eta(-1)a\,(\nu(-1)b)^2)^2/(\nu(-1)b)}{(ab^2)^2/b}=\nu(-1),$$
since $\eta(-1)^2=\nu(-1)^2=1$ (`ratio_algebra`).
