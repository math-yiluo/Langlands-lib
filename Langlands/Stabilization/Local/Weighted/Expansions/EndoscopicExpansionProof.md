# Proof of the endoscopic expansion reductions

`endoscopicExpansion` proves `EndoscopicExpansionStatement`. The argument
follows the proof of the proposition of II.3.9 in Mœglin–Waldspurger (MW),
*Stabilisation de la formule des traces tordue*, vol. 1 (Progress in
Mathematics 316, Birkhäuser, 2016). The section occupies printed pp. 294–296;
the proposition and its proof are on pp. 295–296. Haar coordinates are fixed
throughout, and the factors are the ratios of centre indices with nonelliptic
ambient terms set to zero.

In the quasi-split inner case with `M′ = M`, MW observe that no term changes
when the endoscopic superscripts are removed, so the assertion is (ii) of the
proposition of II.3.2. The Lean proof makes this step by rewriting the
hypothesised ordinary expansion with `rhoIdentityJ_eq`. In the remaining case
the proof separates the calculation on quotient distributions from the
estimates on functions.

1. `induce_transfer` proves the second transfer identity on p. 296 on a
   representative of the stable quotient. The difference of the two
   restrictions of a test belongs to the sum of the vanishing subspace and
   the stable kernel, so the stable distribution kills it.
2. Apply the kernel condition of II.1.15 to a family supported at the one
   intermediate parameter `i`, with entry the induced distribution. By
   `endoscopicIntegral_transfer` its transferred value has the same weighted
   integral as that family. `w_quotient` expands the individual integral,
   leaving precisely the ambient lifts of `i`. `pair_sum` extends this
   equality to tensors by checking pure tensors and sums. `sum_lifts`
   interchanges the finite sums over lifts and smaller lattice classes and
   moves the isogeny pullback through the resulting linear combination.
3. `regroup` applies `LeviProjection.sum_column` to the germs pulled back to
   the original split component. The intermediate centre index is nonzero,
   so the product of the two ratios is the original ratio. The projection
   value `none` contributes zero. Substitute `sum_lifts` in each remaining
   fibre and use `EndoscopicRow.pair_classes` to collect the smaller classes
   by their image lattice. This gives exactly the pairing with the
   endoscopic coefficient on the original induction quotient.
4. `pulled_expansion` transports each positive power saving by `errorPullback`
   and each representative germ by `X.pull`. For a nonelliptic parameter
   take zero after weighting. Choose the weighted representatives and sum
   them. Finite induction with `Equivalent.add` preserves equivalence, and
   linearity gives the sum of the germs computed in `regroup`.
