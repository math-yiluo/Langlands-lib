# Right ends of twisted Speh blocks

The module shows that a twisted Speh block `V[s] = V ⊗ |det|^s` has no irreducible subquotient
with a prescribed cuspidal right end `κ`, once the real part of `κ` lies strictly below the
right ends of the columns of the Speh rectangle. Through the inverse-transpose pullback
`θ = hermitianItPullback`, this is stated as left reducedness of `θ(V[s])` for a
representative of the dual cuspidal datum `dualDatum κ`. This is the source half of the
argument of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.2, assertion (5),
printed pp. 620–621. MW read off the end `ρ[-t-a-1]` of the cuspidal support. Here the
Zelevinsky form of the Speh representation (its columns) supplies all the information on
right ends that is needed.

## Products of segment socles

* `leftReduced_of_subsingleton`, `hasFiniteLength_of_subsingleton`: a representation with at
  most one vector is left reduced for every supercuspidal and has finite length.
* `itPullback_socle_leftReduced`: let `Z` be a segment socle of `Γ`, and let `κ'` be a cuspidal
  datum represented by `A` with `dualDatum (last Γ) ≠ κ'`. Then `θZ` is left `A`-reduced and
  has finite length. Proof: `θZ` is the smooth dual of `Z` (Gelfand–Kazhdan,
  `nonempty_itPullback_iso_contragredient`; `Z` is admissible by
  `CuspidalSupport.cuspidalEmbedding`). The smooth dual is a segment socle of the dual segment
  `Γ.dual` (`IsSegmentSocle.contragredient`), whose beginning is `dualDatum (last Γ)`. The
  socle clause of `leftCuspidalDerivativeLemma` applies.
* `reversedPullbackDatum`, `nonempty_itPullback_induced_iso`: `θ` of the product of a
  segment-product datum `D` is the product of the datum with the segments of `D` in reversed
  order and the pullbacks of its blocks (`hermitianItPullbackProductIso`).
* `itPullback_datum_leftReduced`: let the blocks of `D` be segment socles, and suppose no
  segment of `D` has `dualDatum (last Γ) = κ'`. Then `θ(D.induced)` is left `A`-reduced and has
  finite length (`datum_leftReduced`, module `MoeglinWaldspurgerDatumReduced`).

## Speh blocks

Throughout, `δ` is an irreducible unitarizable square-integrable representation of `GL_n(F)`,
`V` a Speh block for `(δ, k)` (`IsSpehBlock`, module `SpehPairDominationInputs`), `δ` the head
of the segment `Δ` of length `ℓ`, and `c₀ = (Δ.twist ((ℓ - 1)/2)).base` the centre of `Δ`.

* `eq_zero_or_isIrreducible_range`, `IsSpehBlock.subsingleton_or_isIrreducible`: a Speh block
  is zero or irreducible. It is the image of a value of the normalized longest intertwining
  operator, and a nonzero such value has irreducible image
  (`QuotientImage.isIrreducibleHead_range`).
* `labelCorrectness`: the MW label theorem `MoeglinWaldspurger.LabelCorrectness`, from
  `labelCorrectness_of_derivativeFacts` with the derivative facts `derivativeFacts_LDrel`
  (from `leftCuspidalDerivativeLemma` and `langlandsSubrepresentationRealization`) and the two
  unmatched-compatibility theorems.
* `spehSegmentMultisegment_complexTwist`: the rows of `u(δ, k + 1)` twisted by `|det|^s` form
  Tadić's rectangle `a(k + 1, ℓ)` centred at `ν^s c₀`.
* `IsSpehBlock.exists_columnDatum`: an irreducible `V[s]` embeds into the product of a
  segment-product datum whose blocks are segment socles. Each segment ends at
  `ν^(s + j - (ℓ - 1)/2 + k/2) c₀` for some `j < ℓ`. The chain: `V` is the Speh representation
  (`IsSpehBlock.isSpeh`), hence the Langlands head of its rows
  (`SpehDatum.IsSpeh.isLanglandsHead`). Twisting gives the Langlands head of the twisted rows
  (`multisegmentConstituentCharacterTwistCompatibility`), which form a realized integer
  rectangle (`realize_rectangle_tadic`). By `labelCorrectness` and `dual_rectangle`
  (`realize_dual_rectangle_tadic`), `V[s]` is a label of the transposed rectangle
  `a(ℓ, k + 1)`, whose segments are the columns. That is, `V[s]` is isomorphic to an
  irreducible subrepresentation of a precedence-ordered product of the column socles. The ends
  of the columns come from `tadicCenteredSegment_last`.
* `IsSpehBlock.itPullback_twist_leftReduced`: let `κ = ν^w c`, with `c` and `c₀` represented by
  unitarizable supercuspidal representations, and suppose `Re w < Re s - (ℓ - 1)/2 + k/2`. Then
  `θ(V[s])` is left reduced for a representative of `dualDatum κ` and has finite length. If
  `V` is zero, this is the first item. Otherwise no column ends at `κ`: an equality
  `ν^(s + y) c₀ = ν^w c` forces `Re(s + y - w) = 0`
  (`re_eq_zero_of_cuspidalComplexTwist_eq`), while `y ≥ -(ℓ - 1)/2 + k/2`. So
  `itPullback_datum_leftReduced` applies to the column datum, and the subquotient clause of
  `leftCuspidalDerivativeLemma` passes to the subrepresentation `θ(V[s])`.
