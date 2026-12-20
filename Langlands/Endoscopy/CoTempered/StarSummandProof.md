# The marked reflection in a packet splitting

`Langlands.Endoscopy.CoTempered.starSummand` proves
[`StarSummandStatement`](StarSummand.md). It identifies the character value
in (⋆) with the one used to test the reflection and transfers the scalar
identity from the marked copy of the representation to its inclusion in any
chosen packet splitting. One such test for each inducing occurrence gives
`R.Distinguished`.

## The component of the reflection

`starAmbientValue` first identifies `X.ambient` with the packet member at
`T.ambientOcc`. The equality `T.su` then identifies its component index with
`starGenerator p T.j`. The word `p.flipAll` has zero residual part. Since
`T.one` gives a unique GL index, the sum in `p.component` has exactly one
term if the block has good type. Its coefficient is one and it uses the
first inserted copy, exactly the generator chosen by `starGenerator` in the
full quotient. For the other type the sum is empty and `starGenerator` gives
`none`, which evaluates the same character at zero. Thus in both cases

$$
X.\mathrm{ambientValue}
 = B.\mathrm{sign}\ x\ T.\mathrm{ambientOcc}\ (p.\mathrm{component}\ p.\mathrm{flipAll}).
$$

## Transport and multiplicity one

Fix an occurrence $y=(d,b)$ satisfying `StarAt`, and write $c$ for the
residual class of $d$. The proof of `starOnSummand` compares three inclusions.

1. `move_inclusion` transports `X.incl` to an injective intertwiner $l$ into
   the binary induction. First it identifies the marked members, then the
   inducing data, and finally the paired self-maps. In that order each
   heterogeneous equality becomes an ordinary equality. The hypothesis
   `M.Acts` gives $Cl=zl$ for the binary self-map $C$ and the scalar $z$
   computed above. The ambient occurrence is `N.matchOcc y`, so `N.preserves`
   identifies the source class of $l$ with `N.label c.val b`.
2. Write $F$ for `R.blockInd p T.one T.j c` and $A$ for the reflection
   self-map on `R.ind p c`. The self-map identity of
   [`oneBlock`](OneBlockProof.md) says $CF=FA$. Hence `pull_inclusion`
   gives an injective intertwiner $f=F^{-1}l$ satisfying $Af=zf$.
3. The summand labels for this $c$ are injective. Indeed, equal labels give
   equal ambient labels by `N.preserves`, hence equal ambient occurrences by
   multiplicity freedom. Injectivity of `N.matchOcc` then recovers the two
   equal summand indices over $d$. Apply
   [`Summands.eq_smul_inc`](../Classification/ActsOfALIRProof.md) to $f$.
   Its proof uses vanishing of all other projections and Schur's lemma on
   the matching projection. Thus $f=\lambda i_b$ for the inclusion $i_b$
   in `S c`. An irreducible model contains a nonzero vector, so injectivity
   of $f$ forces $\lambda\ne0$. Cancelling $\lambda$ in $Af=zf$ gives
   $Ai_b=zi_b$, precisely `R.OnSummand`.

Finally `HasStarTests` supplies such a $b$ and diagram for each $d$.
With the specialization, extension at zero and path identity in `StarTest`,
[`starScalar`](StarScalarProof.md) sends the assumed equation (⋆) to
`M.Acts`. Applying the preceding argument to that same $b$ gives the
required witness for $d$.

This comparison connects the selected summand of Corollary 6.5.2 (pp. 118–119)
to the one-summand test motivated by Lemma 6.3.2 (p. 107) in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The existence of the tests and the equation are hypotheses. The passage to
the other summands is separate, as in [LocalHalving](LocalHalving.md).
