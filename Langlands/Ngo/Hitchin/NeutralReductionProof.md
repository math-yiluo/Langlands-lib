# Finite étale covers carrying neutral reductions

`Langlands.Ngo.Hitchin.neutralReductionStatement` proves
`Langlands.Ngo.Hitchin.NeutralReductionStatement`, the geometric lifting
assertion used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), Lemma 4.10.2, pp. 71–72. The proof works
with explicit reductions of torsors and represents the finite choices
on the exceptional fibres by finite étale schemes.

## The finite choices

Let $J\to K$ be the given neutral inclusion on $X$ and let $Q$ be a
$K$-torsor on $S\times X$. By `NeutralFibres` the exceptional points of
$X$ are finite in number, closed and rational. Over each such point $v$,
`mark_nonempty` gives a label map from the restricted torsor to a finite
étale surjective scheme $E_v$ over $S$. Its construction in `NeutralMark`
extends the restricted torsor along the component quotient of $K_v$.
Translation preserves the label exactly for elements in the image of $J$.

`coversOfMarks` applies `Neutral.choices` to all the $E_v$. It produces a
finite nonempty list of surjective finite étale maps $D_j\to S$, each with
a choice of all labels. If $S$ is connected, `NeutralCovers` splits the
product by clopens using the cardinality of a finite fibre. In that case
each $D_j$ is connected. The construction also allows an empty exceptional
set and an arbitrary disconnected parameter scheme.

## The reductions

On each $D_j\times X$ the exceptional points give pairwise disjoint closed
sections. For each section, `Mark.cut` removes the closed part of the
pulled-back torsor on which the label differs from the selected one.
Their finite intersection meets every fibre. Off the sections the entire
group lies in the image of the inclusion. Thus `cutsAlong` in `NeutralMatch`
can use the translation test from `NeutralCut` and the criterion from
`OpenSubtorsor` to make the intersection a $J$-torsor, with the required
map to the restricted $K$-torsor along the inclusion.

## Realizing a given reduction

Suppose $s$ is a rational parameter and $R$ is a reduction of $Q_s$.
For every $v$, `markedPoint` chooses a rational point of $R$ over $v$
and maps it into the original restricted torsor. Its label is a point of
$E_v$ over $s$. The simultaneous lifting property of `choices` gives one
$j$ and a rational point of $D_j$ over $s$ with precisely these labels.
`Lift.specialize` shows that the reduction at this point is isomorphic
to $R$, using simple transitivity to extend agreement of the labels to
an inclusion of images in a common torsor. This supplies the `exhaustive`
field of `ReductionCovers`.
