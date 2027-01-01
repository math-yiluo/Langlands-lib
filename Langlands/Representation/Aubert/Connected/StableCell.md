# Stable lifts for a cell chart

For a chart $D$ in `Langlands.Aubert.General.CellChart` write $P=MN$ for
its inducing parabolic and $Q=MU$ for the parabolic used for Jacquet
restriction. `Stable` records an element $g$ centralizing $M$, an opposite
Iwahori contraction basis for $(U,M,N,g)$, and a natural isomorphism
$\Psi_X:r_Q(X^\vee)\to (r_P X)^\vee$ satisfying `IsStableLiftDuality` for
that element. It also records unimodularity of the action of $N$ on itself
and preservation of short exact sequences by $r_Q$.

`nonempty_stable_of_dynamic` supplies these data for rational points of a
connected reductive group over a nonarchimedean local field, assuming
$N=N(\chi)$, $U=N(\chi^{-1})$, $M=Z(\chi)$ for a cocharacter $\chi$ and
reciprocity of the radical moduli on $M$. It applies
`exists_isStableLiftDuality_of_dynamic` with `uniformCompressionStabilization`.
The dynamic compact containment result for the two radicals gives the last
two properties by `isUnimodularModulus_of_isLimitOfCompactSubgroups` and
`jacquetFunctor_map_isShortExact`.

For induction duality $C:(i_P -)^\vee\to i_P((-)^\vee)$, `Stable.chain`
uses $C$, $\Psi$ and the first adjunction $r_P\dashv i_P$ to form the
Frobenius chain from `SmoothRep.frobeniusChainAdjunction`. All functors here
use the literal subgroup $M$. A `Stable.Comparison` includes an adjunction
$i_P\dashv r_Q$ whose unit $\eta$ equals `D.subgroupUnit`, and a scalar
$c\in\mathbb C^\times$ such that for every smooth $A$,

$$
 r_Q(\mathrm{bidualHom}_{i_P A})\circ\eta_A
 = c\,\mathrm{unit}_{\mathrm{chain},A}.
$$

`Stable.nonempty_comparison` is conditional on `CellSecondAdjunctionStatement`
and an integral formula for $C$ with one measure. It uses the chosen Haar
measure on $U$ for the open-cell normalization. `Stable.Comparison.inChart`
transfers the adjunction to Levi coordinates and `inChart_unit` identifies
its unit with `D.unit`.

This is an internal assembly of the indicated dynamic and cell results.
The stable data exist independently of the assertion about the prescribed
adjunction unit.
