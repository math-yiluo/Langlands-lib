# The same transfer at a shared Levi: proof

`Langlands.Endoscopy.SimultaneousTransfer.sharedLevi` proves
[`SharedLeviStatement`](LeviMatching.md).

## Origin

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.4.11 pp. 95–96 (`moeglin-waldspurger-2016-twisted-stabilization-1`),
define the space $I\mathcal{E}^+(\tilde G(F),\omega)$ by three conditions.
Condition (2) concerns an elliptic endoscopic datum $G'$ and a relevant
Levi $M'$ of $G'$, with associated pair $(\tilde M,M')$. It says that the
constant term of the $G'$-coordinate at $M'$ is the $(\tilde M,M')$-coordinate.
The remark after the Proposition defines the transfer map (4). Its
$(\tilde M,M')$-coordinate is the transfer to $M'$ of the constant term
$f_{\tilde M,\omega}$. The remark states that the image of (4) lies in
$I\mathcal{E}^+$, and gives as reason the construction and I.2.6. Assertion
(i) of the Proposition is the non-archimedean case.

`SharedLeviStatement` is the part of this inclusion that concerns one Levi
chart. The chart may occur in two ambient endoscopic charts $O$ and $P$, and
both must give the same coordinate. The statement is conditional: its
geometric and analytic inputs are listed on the
[statement page](LeviMatching.md). The proof below uses only those inputs
and the comparisons already proved in the modules it imports. It does no
analysis of its own.

## Notation

Write $I(G)$ for the source orbital quotient `(D.tests d).Q` and $I(M)$ for
the Levi quotient `(R.tests m).Q`. For an occurrence $O$ write $S(O)$ for
its stable quotient `O.tests.Q`, and write $S(M_1)$ for the stable quotient
`(T.tests t).Q` of the Levi target. Write $q_G$ and $q_O$ for the class
maps `(D.tests d).classOf` and `O.tests.classOf` from tests to these
quotients. Write $\mathrm{eval}^G$, $\mathrm{eval}^M$, $\mathrm{eval}^O$
and $\mathrm{eval}^{M_1}$ for the evaluations `eval` of the four quotients
at regular points. The Levi matching `a.matching m t Q`
fixes the factors $a$ and the transversals $Q$ once for both occurrences.
Each occurrence brings its own matching `O.matching d`, built from its
factors `O.A` and transversals `O.reps`.

## The source constant term

`SourceRestriction.descent` takes the given `SourceRestriction L D R` and
the convergence data `d` and `m`. Its inputs are `LeviJacobianStatement`,
`LeviDiscriminantStatement`, `ParabolicOrbitStatement`,
`ParabolicTestStatement` and `LeviSeparationStatement`. It supplies a
linear map $c\colon I(G)\to I(M)$. At every common regular point $p$ of the
Levi chart, with image $j(p)$ = `L.ambient p`,

$$
 \mathrm{eval}^M_p(c\,x)=\mathrm{eval}^G_{j(p)}(x).
$$

Every class $c(q_G f)$ is the class of a test $g$ that is pointwise the
constant term `L.chart.constant D.ω f`. These two properties are
the first two clauses of the statement. The uniqueness part of the descent
is not used. The one map $c$ serves both occurrences.

## The two stable constant terms

Fix an occurrence $O$. `StableRestriction.descent` is applied to its
auxiliary Levi `O.W`, its convergence `O.s` and the Levi convergence `t`.
It also takes these data:

- the coherence `O.measures.target` of the neutral measures of `O.S` and
  the coherence `nm.target` of those of `T`, where `nm` is the given
  `n.CompatibleMeasures R T`;
- the central measure law `T.CentralMeasures`;
- the character identity `O.character` and the measure identity `O.common`
  of the occurrence;
- `StableCovarianceStatement`, `StableClassRestrictionStatement`,
  `AuxiliaryTorusStatement`, `LeviJacobianStatement`,
  `LeviDiscriminantStatement`, `AuxiliaryOrbitStatement`,
  `AuxiliaryTestStatement` and `StableSeparationStatement`.

It supplies a linear map $b\colon S(O)\to S(M_1)$ with the regular
evaluation formula

$$
 \mathrm{eval}^{M_1}_p(b\,y)=\mathrm{eval}^{O}_{j_1(p)}(y)
$$

at every common regular point $p$ of `O.W`, with image
$j_1(p)$ = `O.W.up.ambient p`. Each $b(q_O f)$ is the class
of a test that is pointwise `O.W.constant O.S f`. The same application with
$P$ in place of $O$ gives $b'\colon S(P)\to S(M_1)$.

## The row comparisons

For $O$, `Compatible.restricts` is applied to the compatibility
`O.compatible`, the source restriction and the source coherence
`O.measures.source`. It also takes `nm.target`, the torus measure law
`T.TorusMeasures`, and the evaluation formulas for $c$ and $b$ found above.
Its inputs are `NormClassStatement`, `LeviClassDescentStatement`,
`LeviCentralizerStatement`, `DiscriminantConjugacyStatement`,
`OrbitalCharacterStatement`, `StableLocalStatement` and
`CommonDensityStatement`. It proves

$$
 (O.\mathrm{matching}\ d).\mathrm{Restricts}\ (a.\mathrm{matching}\ m\ t\ Q)\ c\ b .
$$

With the two formulas for $b$, this is `O.Restriction d m t Q c b`. The
same argument with $P$ and $b'$ gives `P.Restriction d m t Q c b'`.

## The transfer equations

Let $U$ and $U'$ be transfers for `O.matching d` and `P.matching d`, and let
$Z$ be a transfer for `a.matching m t Q`. The first clause of
`RowRestrictionStatement`, applied to the restriction for $O$, gives
$b\circ U=Z\circ c$. Applied to the restriction for $P$, it gives
$b'\circ U'=Z\circ c$. Both identities have the same right-hand side
because both occurrences use the same $c$, the same Levi matching and the
same $Z$. No representatives or coefficients are compared beyond what
`Compatible.restricts` does on each row.
