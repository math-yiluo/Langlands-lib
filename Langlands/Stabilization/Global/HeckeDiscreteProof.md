# The global compression trace and its level expansions

The theorem `Langlands.Stabilization.Global.heckeDiscrete` proves
[`HeckeDiscreteStatement`](HeckeDiscrete.md). Fix a map $q$ on compatible Hecke
classes, a radius $t$ and a value $c$. The global selection `parts q t c`
consists of all isotypic parts of the canonical right action that occur for a
pair of the fibre $T_S$ of $q$ over $c$ at radius $t$, for some admissible
finite set $S$. The hypotheses are `HeckeLevelsStatement`, the condition
`HeckeDiscrete.Covers` for this fibre, and trace class of the global
compression `operator q t c f` on every test $f$.

The proof uses the abstract regrouping result of
[`VisiblePartition`](../Spectral/VisiblePartition.md) for blocks of isotypic
parts and the operator trace identities `operatorTrace_add` and
`operatorTrace_smul`.

## Linearity and uniqueness of the trace

On each vector $x$ the canonical integrated action of a test $f$ is the Bochner
integral of $f(z)\,\rho(z)x$ over the adelic group. Both integrands in a sum
are integrable by `isometricActionIntegrand_integrable` and
`HeckeDiscrete.test`. Addition and scalar multiplication of tests therefore
pass through the integral (`integral_add`, `integral_smul`) and through the
compression `summandCompression` to the closed span of the global selection;
this is `operator_add` and `operator_smul`. With trace class of the global
compression, `operatorTrace_add` and `operatorTrace_smul` make
$f\mapsto\operatorname{tr}(\text{operator }f)$ a complex linear form on the
global test space. It satisfies `IsTrace`, and any linear form satisfying
`IsTrace` has the same value on every test, hence equals it
(`existsUnique_isTrace`).

## Comparison at a level

Fix an admissible finite set $S$ with joint labels $J$. The family of sets
`J.ordinaryParts a`, for $a$ in the fibre $T_S$, is a `VisiblePartition` of the
global selection for the outside subgroup at $S$
(`HeckeDiscrete.visiblePartition`): each block lies in the global selection by
its definition, and disjointness of the blocks and coverage of every global part
with nonzero outside fixed vectors are the two clauses of `Covers` at $S$.

Let $f$ be a test at level $S$. It is left invariant under the outside subgroup,
so by `SelectedTrace.action_leftFixed` its integrated action takes values in the
outside fixed vectors. Given a linear form $R$ satisfying `IsTrace`, the global
compression of $f$ is trace class with trace $R(f)$. Then
`VisiblePartition.traceClass` gives trace class of `J.ordinaryOp f a` for each
$a\in T_S$, and `VisiblePartition.hasSum` gives the unconditional sum

$$
\sum_{a\in T_S}\operatorname{tr}(\texttt{J.ordinaryOp f a}) = R(f).
$$

For each block, `VisiblePartition.hasSum_fixed` identifies the trace of
`J.ordinaryOp f a` with the unconditional sum of the outside fixed traces over
the isotypic parts in that block. The canonical selected term `J.ordinaryTerm f a`
is the sum of the same fixed traces over the parts preserved by the twist,
applied to the integrated action composed with the twist. For the identity twist
every part is preserved and the composition is the integrated action itself, so
reindexing by `Equiv.subtypeUnivEquiv` gives
$\texttt{J.ordinaryTerm f a} = \operatorname{tr}(\texttt{J.ordinaryOp f a})$
(the private lemma `ordinary_term`). Substituting this equality in the sum of
block traces gives the sum of the selected terms. This proves
`atLevels_of_isTrace`: `IsTrace` implies `AtLevels`.

## Converse

Two linear forms satisfying `AtLevels` are equal (`atLevels_unique`). Indeed,
an arbitrary test $f$ has a Hecke bound $b$. The uniform assertion of
`HeckeLevelsStatement`, applied to the level family of the stage with the
initial set $V$ of the stage, gives an admissible $S\supseteq V$ such that
every test with bound $b$ lies at level $S$. At this level both forms are the
sum of the same family of block traces, so they agree at $f$ by uniqueness of
unconditional sums in $\mathbb C$.

Finally, let $R'$ be the trace form constructed above. It satisfies `AtLevels`
by the comparison at a level. If $R$ satisfies `AtLevels`, then $R=R'$ by
`atLevels_unique`, so $R$ satisfies `IsTrace`. Together with the comparison this
proves that `IsTrace` and `AtLevels` are equivalent for every linear form, and
with `existsUnique_isTrace` it proves `HeckeDiscreteStatement`.
