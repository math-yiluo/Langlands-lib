# Continuity of the two changes of basis

`PW.paleyWienerChange` proves `PW.PaleyWienerChangeStatement`, the analytic
step of MW IV.1.5, printed pp. 437–438, where conditions (6) and (7) on the
two change-of-basis matrices are shown to globalize the blockwise
isomorphisms of Paley–Wiener spaces.

## Notation

For a matrix `A : Rows P Q` write $S_j$ for the finite set `A.row j` of
columns used by row $j$, $a_{ji}$ for `A.coeff j i`, $M$ for `A.width` and
$C$ for `A.bound`, so that $|S_j|\le M$ and $|a_{ji}|\le C$ for
$i\in S_j$. Write $W_k(w)$ for the weight `weight r (size k) N w` of index
$k$ at a fixed radius $r$ and degree $N$.

## The pointwise estimate

For $i\in S_j$, `Rows.transport` identifies the parameter spaces of $i$ and
$j$ along the equality of their dimensions; `Rows.differentiable_transport`
and `Rows.weight_transport` show by `subst` that it preserves
differentiability and pointwise weighted bounds. Equality of the sizes on
$S_j$ gives $W_i(w)=W_j(w)$. Hence, if $W_i(w)\lvert f_i(w)\rvert\le K$ for
all $i$ and $w$, with $K\ge 0$, the triangle inequality gives

$$
W_j(w)\lvert (Af)_j(w)\rvert
\le \sum_{i\in S_j}|a_{ji}|\, W_i(w)\lvert f_i(w)\rvert
\le |S_j|\, C K \le M C K .
$$

`Rows.weighted_le` proves this estimate. Each output function is a finite
linear combination of transported entire functions, so it is entire.
`Rows.full` combines the two facts: `A.raw` maps families of exponential
type $r$ in the sense of `Data.Full` to such families. This defines the
restriction `Rows.stageMap r` of `A.raw` to the stage of radius $r$.

## Continuity on each stage

Apply the pointwise estimate with $K$ equal to the input seminorm
$p^P_{r,N}(f)$, which bounds every weighted point value by
`Data.point_le`, and take the supremum over all output points with
`Data.seminorm_le`. This proves `Rows.seminorm_le`:

$$
p^Q_{r,N}(Af) \le M C\, p^P_{r,N}(f).
$$

A bound by a single seminorm of the source gives continuity of the stage
map by `WithSeminorms.continuous_of_isBounded`
(`Rows.continuous_stageMap`). Since the underlying family of
`A.stageMap r f` is `A.raw` of the underlying family of $f$ by
definition, `Rows.actsOnStage` proves `Rows.ActsOnStage` for every radius.

## The inductive limit

The union of the stages is mapped into the union of the stages, so
`A.raw` restricts to a linear map `Rows.map` between the Paley–Wiener
spaces. Composed with the inclusion of the stage of radius $r$, it is the
stage map followed by the inclusion into the target, which is continuous
by `Data.continuous_incl`. The universal property `Data.continuous_iff` of
the locally convex inductive limit topology therefore gives continuity
of `Rows.map`.

`Rows.leftInverse` passes the algebraic identity
`Function.LeftInverse B.raw A.raw` to the restricted maps, since both sides
have the same underlying families. Applying it in both orders, the two
restricted maps form a continuous linear equivalence
(`ContinuousLinearEquiv.equivOfInverse`), and its two compatibility
formulas with `A.raw` and `B.raw` hold by definition.
