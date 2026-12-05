# Expansion of irreducible traces in basic traces for the Harris similitude group

The module `Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs` states, for
the Harris similitude group \(G\) of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`,
the expansion of the trace of an irreducible admissible representation in traces
of tempered representations and of basic representations induced from proper
cuspidal parabolic subgroups, together with the holomorphy of the latter traces in
the continuous parameter. It defines the structure `BasicTraceFamily` and the
proposition `HarrisBasicTraceExpansionStatement`. The file states the expansion
and does not prove it.

The module `Langlands.Shimura.PEL.HarrisIntegralTraceExtensionReduction` proves
that `HarrisBasicTraceExpansionStatement D C ρ` implies
`HarrisIntegralTraceExtensionStatement D C ρ` of
`Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs`.

Throughout, \(\sigma\) is `D.rationalInvolution`, \(G\) is the group of real points
`AlgebraInvolution.Points σ ℝ`, \(G_1\) is the norm-one subgroup `normOne σ`,
\(\chi\) is a character of the centre of \(G\), and \(\mu\) is a measure on \(G_1\).
Traces are those of `RealRepresentation.HasTrace`: `P.HasTrace μ f c` says that
the operator \(\int_{G_1} f(g)P(g)\,d\mu(g)\) is trace class with trace \(c\).

## Basic trace families

`BasicTraceFamily D C χ μ` records the traces against \(\mu\) of the basic
representations \(\pi_{\delta,\nu}\) obtained from one discrete-series or
nondegenerate limit of discrete-series representation \(\delta\) of the Levi
component \(M\) of a proper cuspidal parabolic subgroup \(P=MAN\), with central
character \(\chi^{-1}\).

*Parameters.* In Clozel and Delorme (printed p. 194) the continuous parameter
\(\nu\) of \(\pi_{\delta,\nu}\) runs through the full complex dual
\(\mathfrak a^*_{\mathbb C}\) of the Lie algebra \(\mathfrak a\) of \(A\). The
group \(G\) is the direct product of the positive real scalars \(A^+\) and the
norm-one group \(G_1\) (`splitCentreEquiv` in
`Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`), and the Lie algebra
\(\mathfrak a_G\) of \(A^+\) lies in \(\mathfrak a\). The central character
\(\chi^{-1}\) fixes the restriction of \(\nu\) to \(\mathfrak a_G\), so within the
family \(\nu\) varies over an affine slice of \(\mathfrak a^*_{\mathbb C}\) whose
direction is \((\mathfrak a/\mathfrak a_G)^*_{\mathbb C}\). The structure uses
relative coordinates on that slice, identified with \(\mathbb C^d\), and
\(d=\dim\mathfrak a-\dim\mathfrak a_G>0\) because \(P\) is proper. Below,
"parameter" means this relative parameter. At an imaginary relative parameter
\(it\), \(t\in\mathbb R^d\), the restriction of \(\pi_{\delta,\nu}\) to \(G_1\) is
unitary.

Its fields are:

- `dim` and `dim_pos`: the number \(d>0\) of relative coordinates, the
  parameter space being `Fin dim → ℂ`;
- `trace f ν`: the trace of the test function `f : TestFunction σ χ` on the
  basic representation with relative parameter \(\nu\);
- `differentiable_trace`: for a `K_∞`-finite test function
  (`IsLeftCompactFinite D C f.toFun`), \(\nu\mapsto\) `trace f ν` is
  complex-differentiable on all of \(\mathbb C^d\), that is, entire;
- `length t` and `constituent t k`, for \(t\in\mathbb R^d\): the irreducible
  constituents, listed with multiplicity, of the basic representation at the
  imaginary relative parameter \(it\), as elements of `RealRepresentation D C`;
- `isTempered_constituent` and `hasCentralCharacter_constituent`: these
  constituents are tempered (`IsTempered μ`) with central character
  \(\chi^{-1}\);
- `trace_imaginary`: for a `K_∞`-finite test function \(f\) and \(t\in\mathbb R^d\),
  if every constituent \(\pi_k\) at \(it\) has the trace \(c_k\) of \(f\), then
  `trace f (i t)` is \(\sum_k c_k\). Here \(it\) is the point
  `fun l => (t l : ℂ) * Complex.I`.

The structure abstracts, from the inducing parabolic subgroup \(P\) and the
representation \(\delta\) of its Levi component, exactly the trace properties
that the reduction in `HarrisIntegralTraceExtensionReduction` uses; it does not
mention \(P\), \(M\) or \(\delta\).

## The expansion

Let `ρ` be an algebraic representation of the base change of \(\sigma\) to a
coefficient field `L`, with algebra maps \(\mathbb Q\to L\to\mathbb C\), on a
finite-dimensional `L`-module `W`. `HarrisBasicTraceExpansionStatement D C ρ` says: if `ρ` is
irreducible after extension to \(\mathbb C\) (`IsIrreducibleCoefficient D ρ`),
then for every character \(\chi\) of the centre of \(G\), every Haar measure \(\mu\)
on \(G_1\) and every \(P\) in `RealRepresentation D C` with central character
\(\chi^{-1}\) there are

- finitely many representations \(Q_1,\dots,Q_m\) in `RealRepresentation D C` with
  integers \(a_1,\dots,a_m\),
- finitely many basic trace families \(B_1,\dots,B_l\) with parameters
  \(\nu_j\) of \(B_j\) and integers \(b_1,\dots,b_l\),

such that

1. each \(Q_i\) is tempered with central character \(\chi^{-1}\), and \(Q_i\) has
   the infinitesimal character of the contragredient coefficient
   (`HasDualInfinitesimalCharacter D C ρ`) exactly when \(P\) has;
2. for each \(j\), only finitely many \(t\in\mathbb R^d\) have a constituent of
   \(B_j\) at \(it\) with the infinitesimal character of the contragredient
   coefficient;
3. for every `K_∞`-finite test function \(f\) and all traces \(c_i\) of \(f\) on
   the \(Q_i\), the representation \(P\) has the trace
   \[
   \sum_i a_i c_i+\sum_j b_j\,\operatorname{tr}\pi_{\delta_j,\nu_j}(f)
   \]
   of \(f\), where \(\operatorname{tr}\pi_{\delta_j,\nu_j}(f)\) is
   `(B j).trace f (ν j)`.

The trace-class property of the operator of \(f\) on \(P\) is part of the
conclusion of item 3.

## Origin

The proposition is a derived form of the following facts from Clozel and
Delorme, *Paley-Wiener invariant II*, for a group \(H\) with compact centre in
their setting.

- *Basic representations* (Introduction, printed p. 194). For a cuspidal
  parabolic subgroup \(P=MAN\), a nondegenerate limit of discrete series
  \(\delta\) of \(M\) and \(\nu\in\mathfrak a^*_{\mathbb C}\), the representation
  \(\pi_{\delta,\nu}\) induced from \(\delta\otimes e^{\nu}\otimes 1\) is called
  basic. It is unitary when \(\nu\in i\mathfrak a^*\).
- *Holomorphy* (Théorème 1, implication (a)\(\Rightarrow\)(b)(ii), printed
  p. 195). For \(f\in C_c^\infty(H,K)_r\), \(\nu\mapsto\operatorname{tr}\pi_{\delta,\nu}(f)\)
  is a Paley–Wiener function on \(\mathfrak a^*_{\mathbb C}\), in particular
  entire. This gives `differentiable_trace`.
- *Tempered representations* (§2.1, printed p. 198). Every irreducible tempered
  representation is a basic representation \(\pi_{\delta,\nu}\) with imaginary
  \(\nu\), and the reducibility of these unitary basic representations is
  described by the theory of Knapp and Zuckerman: each is a finite direct sum of
  irreducible tempered representations, all with its infinitesimal character.
  This gives the constituents and `trace_imaginary`.
- *Expansion* (§5.2, printed p. 212). By a theorem of Harish-Chandra and
  Zuckerman, the Grothendieck group of Harish-Chandra modules of finite length
  is generated over \(\mathbb Z\) by the basic representations, and in an
  expansion \(\pi=\sum n(\delta,\nu)\pi_{\delta,\nu}\) of an irreducible \(\pi\) the
  basic representations with \(n(\delta,\nu)\ne0\) have the infinitesimal
  character of \(\pi\). Since the centre acts on each basic representation by a
  character, the expansion can be restricted to basic representations with the
  central character of \(\pi\).

The proposition sorts the terms of the expansion. The basic representations
with \(P=H\) (discrete series and nondegenerate limits of discrete series of
\(H\)) and those with imaginary \(\nu\) are sums of irreducible tempered
representations with the infinitesimal character of \(\pi\); they give the
\(Q_i\). The remaining terms come from proper parabolic subgroups and give the
families \(B_j\). Integrality of the trace of \(f\) on \(\pi\), as Kottwitz uses it
(printed p. 657), comes from the integrality of the coefficients
\(n(\delta,\nu)\).

*Infinitesimal characters.* The Library expresses infinitesimal characters
through `HasDualInfinitesimalCharacter D C ρ`: the centre of
\(U(\mathfrak g)\) acts on \(P\) by the scalars by which it acts on the
contragredient of the complexified coefficient. The proposition is phrased
through this predicate rather than through a second notion of infinitesimal
character. "\(Q_i\) has the infinitesimal character of \(P\)" implies item 1, and
item 2 follows from the fact that the infinitesimal character of
\(\pi_{\delta,\nu}\) is given by \(\Lambda_\delta+\nu\) up to the Weyl group, where
\(\Lambda_\delta\) is the infinitesimal character of \(\delta\). Within a family
\(\nu\) is the fixed component on \(\mathfrak a_G\) plus the imaginary relative
parameter \(it\), and for fixed \(\delta\) the infinitesimal character equals a
given one for only finitely many \(t\). The hypothesis `IsIrreducibleCoefficient D ρ`
makes the complexified coefficient nonzero and irreducible, so its centre acts
by one scalar for each central element and the predicate pins down one
infinitesimal character. Without it, for \(W=0\) the predicate holds for every
representation on which the centre of \(U(\mathfrak g)\) acts by scalars, and
item 2 fails.

*Scope.* The sources work with functions finite under left and right
translations by \(K\), on the real points of a connected reductive group. The
proposition concerns `K_∞`-finite `TestFunction`s (finite under left
translations), the representations of \(G\) with central character
\(\chi^{-1}\) and traces over \(G_1\), with the differences described on the
Markdown page of `HarrisPseudoCoefficientInputs`. Neither the sources nor this
module carry out that passage, and the proposition is a premise.

## Sources

- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les
  groupes de Lie réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990),
  193–228, `clozel-delorme-1990-invariant-paley-wiener-II`. Introduction,
  printed p. 194: basic representations; Théorème 1, printed p. 195; §2.1,
  printed p. 198: tempered representations as basic representations and their
  reducibility; §5.2, printed p. 212: the theorem of Harish-Chandra and
  Zuckerman and the infinitesimal characters in the expansion.
  [Original article](https://doi.org/10.24033/asens.1602)
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Printed p. 657: the expansion of
  the representations in \(\Pi_\infty\) in standard characters with integral
  coefficients.
  [Original article](https://doi.org/10.1007/BF02100620)
