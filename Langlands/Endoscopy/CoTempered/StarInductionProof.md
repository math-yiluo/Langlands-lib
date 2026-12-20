# Proof of the induction for the scalar equation

`Langlands.Endoscopy.CoTempered.starInduction` proves
[`StarInductionStatement`](StarInduction.md) with the universe parameters
`u g r i o w v j` and the hypotheses of the statement unchanged. It follows
the induction of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §7.2, pp. 124–126: the initial case is §7.3 and the
three alternatives of Lemma 7.2.3 are cases (a), (b) and (c), treated in
§§7.4–7.6. All representation theory enters through the hypotheses; the
proof only arranges the induction and composes the supplied implications.

## Strong induction on the degree

Fix the chain implication `StarChainStatement`, the scalar implication
`StarScalarStatement`, the implication for the degree-zero endpoint, a
family `X : I → StarCaseData W` with parabolics `P`, the five hypotheses on
the family and an index `k`. The proof generalizes the degree
\(n=\)`(X k).D.factors.n` of the inducing parameter and applies
`Nat.strong_induction_on` to \(n\), with `k` generalized. The induction
hypothesis therefore gives the equation `(X l).D.Equation` for every member
`X l` of the family whose degree is smaller than \(n\). In the source the
induction variable is the dimension of the standard representation of the
dual group of \(G_0\).

If `(X k).Almost (P k)` holds, the hypothesis for the initial case gives
the equation. The remaining cases assume that the inducing representation
is not almost supercuspidal for `P k`.

## The chain of Lemma 7.2.3

The private lemma `chain_of_derivatives` turns `StarCaseData.Derivatives`
into a chain `C : StarChain (X k).φ₀ (X k).p₀` satisfying `C.CaseA`,
`C.CaseB` or `C.CaseC`. It unpacks the derivative system `S`, the
representation `σ`, the criterion `S.Criterion`, a realization
`R : FirstWitnessRealization` and the comparison of the pairing values `p₀`
with the corrected generator values on the blocks of `φ₀`. The theorem
`firstDerivativeWitness` applied to `R` and the failure of almost
supercuspidality gives a block `(ρ, l)` with `2 ≤ l` in `S.param σ`, whose
derivative is nonzero when its multiplicity is one. The identity
`R.param : S.param σ = φ₀`, used from right to left, restates the pairing
comparison and the goal in terms of `S.param σ`. `StarChainStatement` then
gives the chain; its further conclusions (the block of the chain is `ρ`,
`l ≤ C.d` and `C.d ≡ l mod 2`) are not needed. The lemma installs the
topology on the field of the factors by the same
`(fieldData X.D.factors.F X.D.factors.E).topology` that defines
`StarCaseData.Parabolics`, `Almost` and `Derivatives`.

## Cases (a) and (b)

In both cases the hypotheses give `(X k).Smaller X`: a datum `Y` of degree
smaller than \(n\), an implication from `Y.Equation` to the equation for
`X k`, and either `Y = (X l).D` for some index `l` or the endpoint
conditions `Y.b = 1`, `Y.factors.n = 0`, `Y.ambient = Y.residual` and
`HEq Y.su Y.eτ`. One step `step` treats both cases. If `Y = (X l).D`, the
degree of `X l` is that of `Y`, so the induction hypothesis gives
`(X l).D.Equation`. At the endpoint the degree-zero implication gives
`Y.Equation`. In both cases the implication supplied with `Y` gives the
equation for `X k`.

## Case (c): the smaller mixed instance

Here the hypothesis gives `(X k).MixedStep`: a datum `Y` with maps
`M : StarMaps Y`, the degree inequality, `M.Specialization`, the
commutative diagram `MainDiagram.Commutes M.top M.paired M.vertical
Y.factors.ratio`, the action `M.Acts`, and an implication from
`Y.Equation` to the equation for `X k`. The diagram provides a constant
\(c\) with `LocalFactor.ExtendsAtZero Y.factors.ratio c`, the inequality
\(c\neq 0\), and for every vector \(v\) the identity
`downAcross M.paired M.vertical v = c • acrossDown M.top M.vertical v`.
Since `MainDiagram.downAcross` and `MainDiagram.acrossDown` are
abbreviations for the two compositions, this identity is by definition the
path identity `M.paired (M.vertical v) = c • M.vertical (M.top v)` required
by `StarScalarStatement`. The scalar implication applied to `M`, the
specialization, \(c\), the extension and the path identity gives
`M.Acts ↔ Y.Equation`. Its forward direction applied to the action
`M.Acts` gives `Y.Equation`, and the implication supplied with `Y` gives
the equation for `X k`.

Thus the equation at the smaller mixed instance is derived from the action
of the paired operator on the selected inclusion and from the specialized
diagram for the same `Y` and `M`. The induction hypothesis is not applied
to `Y`, which need not belong to the family. Neither the degree inequality
nor \(c\neq 0\) is used in this case.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`: the outline of the
induction at the end of §7.2, pp. 124–126, Lemma 7.2.3 on p. 125, the
initial case §7.3 from p. 126, and Corollary 6.5.2, pp. 118–119, for the
scalar step.
