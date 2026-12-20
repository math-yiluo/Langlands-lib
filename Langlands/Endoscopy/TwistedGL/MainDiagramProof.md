# Commutativity on the standard projection for twisted GL

The theorem `mainDiagram` proves `MainDiagramStatement` by applying
`MainDiagram.assemble` to `matchedRows`, `rowImageIdentification`,
`rightRectangle`, `pinnedRows` and `middleRectangle`.
The proof combines the three rectangles of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Theorem 3.4.2, pp. 70–77, using the standard modules
of §3.3, pp. 67–69. The registered PDF is `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## The two orders and the projection

Start with the given discrete series on the strings. `stringProjection`
gives tempered blocks, strict decrease of the exponents in each row and
weak decrease in the global order \(r\). It also supplies regular normalized
row reversals \(Q\), a unique normalized reordering \(A\) from the global
order to row order, and a Speh family. For every such \(Q,A\), apply the
realization for that family. Write \(q_i\) for the row maps onto the images
\(J_i\), and \(d\) for `fromRows` of these maps at zero outer shift. This
is definitionally `rowQuotient` for \(Q\). The realization gives unitarizable
irreducible row quotients and `IsStandardProjection` for \(dA\). In particular
\(dA\) is a nonzero surjection realizing the irreducible head and spanning
the space of intertwiners to its target.

The matching hypothesis on \(\sigma\) allows `twistedWeyl` to identify its
refinement on the pinned rows with \(\rho\) and give the equality
\[
 w'=\operatorname{blockPermutation}_{\mathrm{second}^{\mathrm{rev}}}
          \bigl((r^{-1}\rho\theta(r))^{-1}\bigr).
\]
The inverse in the argument of `blockPermutation` accounts for its
index convention. The normalized operator on the upper row uses
\(r^{-1}\rho\theta(r)\) and the one on the lower row uses \(\sigma\).

## Descent to the specified quotients

The matching theorem gives primed data \(\delta',J',q'\). Fix **any** such
data and any given family \(e\) of equivalences of corresponding blocks.
Temperedness and the quotient hypotheses transfer to the primed rows.
Each \(q_i\) is onto by `localImageQuot_surjective`, so the matching theorem
also gives surjectivity of every \(q'_i\).

`descend` uses `rowQuotientFactorization` to choose regular primed
reversals. The row image identification carries \(J'_i\) to the primed
image by an equivalence \(j_i\) taking \(q'_i\) to the primed image map.
The right rectangle supplies an equivalence \(k_i\) from this image to
\(J_i\) by descent of \(e_i\). Thus \(b_i=k_i j_i\) satisfies
\[
 b_i q'_i=q_i I(e_i)
\]
with `yEquiv` identifying the two models of the row induction.
`descent_unique` uses surjectivity of \(q'_i\) and of the inverse model
equivalence to test any two descents on every vector. Put \(d'\) equal to
`fromRows` of \(q'\) at zero. By `inducedBlockMap_comp`, the induced map
of \(b\) is the composite of those of \(j\) and \(k\). The induced row
image identification and the right rectangle now give a normalized
reordering \(A'\) and
\[
 d A I(e_2)=I(b)d'A',
\]
where \(e_2\) lists precisely the given maps in global order. The paper
uses compatible Whittaker normalizations. Here compatibility is expressed
by reusing the same block maps and descending them. There is no assertion
that an arbitrary input family preserves a Whittaker functional.

## Pinned pullbacks and the middle rectangle

Let \(P_2,P_1,P\) be the pinned pullbacks on the global order, row order
and induced quotient. The first left square follows directly from
`pinnedValue` applied to \(A\), using temperedness on the sorted list and
the invariance of the additive character. It gives a normalized
\(A_\theta\) with \(A_\theta P_2=P_1 A\). The pinned rows theorem gives
row maps whose induced projection is \(d_\theta=P d P_1^{-1}\) after
identifying the models. `transport_apply` cancels the inverse on the
sections \(P_1 f\).

Apply the middle rectangle to the pinned rows. The two sorting orders
are \(\theta(r)\) and \(r\), transported along equalities of lengths.
The first sorted list has its exponents reversed and negated, so its
real parts still decrease weakly. The matched parameter identity gives
the second decrease. For the first sorted model `reflected_models`
commutes pinned transport with permutation of the shape, blocks and
parameter. For the second one `sorted_models` permutes the three
matched equalities together. `MatchedProjections` identifies the
permuted projection with \(d'\) on the given row maps.

`align` eliminates the equalities of the six inducing lists and the two
projections. A reordering satisfies `IsNormalizedTo` by the cancellation
of the sorting permutations. Uniqueness of `IsNormalizedValue` and proof
irrelevance for the target identifications give uniqueness of
`IsNormalizedTo`. This identifies the two vertical reorderings in the
middle rectangle with \(A_\theta,A'\). Its horizontal normalized maps
\(U,R\) are bijective and satisfy
\[
 d'A'U=R d_\theta A_\theta.
\]
Only the four regular arrows of the rectangle enter this argument. The
dotted operator on row order in the paper can have a pole at the point
of interest, as in Example 3.4.3, pp. 77–78.

## Equality on sections

The two twisted operators are \(X=I(e_2)UP_2\) and \(Y=I(b)RP\).
`twisted` constructs each as a linear equivalence using bijectivity of
all three factors. The induced block maps are bijective by induction of
blockwise injections and surjections. Uniqueness of pinned pullback and
of the normalized value fixes the composite. The pullback intertwines the
action precomposed with the twist. Applying this identity at \(\theta(g)\)
and using \(\theta^2=1\) gives the required covariance, since the other
two maps intertwine the ordinary actions. Finally `compare` evaluates
on an arbitrary section \(f\) and obtains
\[
 d A X f = I(b)d'A'U P_2 f
         = I(b)R d_\theta A_\theta P_2 f
         = I(b)R P d A f = Y d A f.
\]
