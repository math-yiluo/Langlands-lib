# The single Levi sum for rational weighted characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.5.4, printed pp. 1068–1069, use the scalar family in (2)
to express the ordinary weighted character in terms of rational ones.
For a fixed $\tilde P$ and a choice of $\tilde Q\in\mathcal P^{\tilde L}(\tilde M)$
for each $\tilde L$, their formula (3) reads

$$
 J^{\tilde G}_{\tilde M}(\tilde\pi_\lambda,f)
 =\sum_{\tilde L\in\mathcal L(\tilde M)}
 \rho^{\tilde L}_{\tilde M}(\pi_\lambda)\,
 J^{\mathrm{rat},\tilde G}_{\tilde L}
 (\operatorname{Ind}^{\tilde L}_{\tilde Q}(\tilde\pi_\lambda), f).
$$

`RhoLeviExpansionStatement` gives the chamber calculation and the trace
identity underlying (3). It works with `IntertwiningFamily` from
`RationalWeightedCharacter`. In this model the input at $f$ is an operator
$I$ and the trace is a complex linear functional on an algebra of operators.

## The scalar factor

Let $R$ be a root set in a finite-dimensional real inner product space and
$a=\mathfrak a_{\tilde M}$ a Levi space. The imaginary parameter is $i\Lambda$
for $\Lambda\in a^*$. Write $e|_a$ for orthogonal projection and
$\check e_{\tilde M}=2(e|_a)/\langle e,e\rangle$ for `restrictedCoroot a e`.
Use the data of `RhoFamily`, with $T\subseteq R$ the real roots entering the
product for the fixed $\tilde P$, $N_e\in\mathbb N$,
$\epsilon_e=(-1)^{N_e}$ and $x_e=\mu(e)+\langle\lambda,\check e_{\tilde M}\rangle$.
The formal statement requires only that $e|_a\ne 0$ and $x_e\notin\mathbb Z$
for $e\in T$, besides $T\subseteq R$. In particular it treats regular base
points and does not assert continuation through the excluded parameters.

Put $r_e(z)=(\Gamma_{\mathbb R}(z)/\Gamma_{\mathbb R}(z+1))^{\epsilon_e}$.
Expanding (1) in (2) gives the factor `rhoCorrection` for a root $e$ of $T$
that is negative in the chamber $S$ of $\tilde P'$,

$$
 c_e(s)=r_e(-x_e)\,r_e(x_e+s/2)^{-1}
             r_e(-x_e-s/2)^{-1}\,r_e(x_e+s),
 \qquad s=i\Lambda(\check e_{\tilde M}).
$$

For the index $\alpha=-e$ let
$p_\alpha(t)=c_e(-i\,2t/\langle\alpha,\alpha\rangle)$ (`rhoShift`).
The sign compensates for evaluating $\Lambda$ on $\alpha|_a$.
Since $e|_a\ne 0$, precisely one of $e$ and $-e$ belongs to $S$.
The statement gives $-T\subseteq R$ and the equality

$$
 \texttt{rhoChambers}(S,\Lambda)
   =\prod_{\alpha\in(-T)\cap S} p_\alpha(\Lambda(\alpha|_a))
   =\texttt{scalarChambers}(S,\Lambda).
$$

This equality holds for all $\Lambda$ with Lean's totalized gamma factors
and inverses. Its analytic meaning is local. Each $p_\alpha$ for
$\alpha\in -T$ is real analytic at zero with $p_\alpha(0)=1$.

## The weighted limit

MW invoke Corollary 6.5 of their reference [2] on p. 1068. The corresponding
scalar product rule is used here as an explicit hypothesis,
`Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviProductStatement`.
See `WeightedCharacter/LeviProduct` for the formulation of Arthur's change
of normalization in *Canonical normalization of weighted characters and a
transfer conjecture*, §2, pp. 5–6, (2.5)–(2.6).

In the `GMFamily` normalization the weighted sum `cM` at $\Lambda$ is
$\sum_S c_S(\Lambda)/\theta_S(\Lambda)$, using the Euclidean volume factors in
`theta`. `HasWeight` means convergence as $\Lambda\to0$ through points where
all those denominators are nonzero, and `weight` takes the limit there.
For $L=\mathfrak a_{\tilde L}\subseteq a$, `rhoLeviCoefficient` is the
`leviCoefficient` of $(-T,p)$, computed on $a$ using exactly the roots of
$R$ and the indices of $-T$ that vanish on $L$. This is the inner coefficient
$\rho_{\tilde M}^{\tilde L}$. For any $c$ agreeing near zero on the chambers
with a smooth family (`IsFamilyGerm`), the product rule gives

$$
 w_M^G(\rho\,c)=\sum_{L\in\texttt{leviSpaces}(R,a)}
       \rho_{\tilde M}^{\tilde L}\, w_L^G(c^L).
$$

The conclusion includes existence of the limit on the left. The induced
family $c^L$ evaluates $c$ in a refining chamber with the parameter extended
from $L$ by orthogonal projection. For $c$ the rational trace family,
`inducedRationalWeightedCharacter` is $w_L^G(c^L)$.

## Passage to the ordinary trace

For the trace conclusion the hypotheses are that `F.rhoFamily` agrees with
`rhoChambers` in every chamber at all displacements, that `RhoNonvanishing`
holds in each chamber near zero, and that `F.ratTraceFamily` satisfies
`IsFamilyGerm`. The five nonvanishing conditions permit cancellation of the
scalar factors in the ordinary and rational operators. Thus the trace of
$\mathcal M I$ agrees near zero with $\rho$ times the trace of
$\mathcal M^{\mathrm{rat}} I$. The filter `approach` defining
`weightedCharacter` uses $\Lambda=\langle z,\cdot\rangle$ off all restricted
root walls. This implies simultaneous nonvanishing of the denominators, so
the same sum computes `F.weightedCharacter`.

The interpretation of the induced trace as the trace for the induced
representation uses the compatibility of intertwining operators with induction
cited by MW on p. 1069. The Lean conclusion uses the induced chamber family
itself. Constructing the representation, its action on $f$, and that
compatibility lies outside this identity.
