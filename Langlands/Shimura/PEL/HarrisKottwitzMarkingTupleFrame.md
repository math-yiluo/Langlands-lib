# Paired integral tuple frames over a prescribed Witt embedding

This module constructs integral period coordinates for a trait fixed tuple at a prescribed embedding of the coefficient field into the Witt fraction field. The frame realizes the Harris alternating PEL form up to a Witt unit. The construction specializes to the embedding of a given crystalline comparison. All declarations lie in `Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod`.

## Embeddings with fixed-field image

Let $Z$ be a Frobenius extension of $\mathbb{Q}_p$ of degree $r$. Suppose that a ring embedding $\iota$ into $\operatorname{Frac} W(k)$ has image exactly the fixed field of $\sigma^r$, where $\sigma$ is the Witt Frobenius. Use $\iota$ to define the algebra structure on the fraction field. The two directions of this assumption give the fixed-field hypotheses of `tupleFrame`. The lemma `embedding_fixed` proves that $\sigma^r$ fixes each $\iota(a)$, and `embedding_descent` writes each fixed element as some $\iota(a)$.

## The pairing identity of `tupleFrame`

`tupleFrame_pairing` states that the frame of `tupleFrame` carries the Harris form. For coordinates $x, y$, apply the dual operator `frameOperator i μ` of the Weil identification $i$ and the polarization $\mu$ to the frame vector of $y$. Evaluating the frame vector of $x$ on the result gives
$$\operatorname{periodUnit}(\operatorname{wittMultiplier}(s)) \cdot \langle x, y\rangle,$$
Here the first factor is the image in the fraction field of the Witt unit `periodUnit` for the period and the Witt image of the multiplier $s$. The second is `harrisHodgePELFormBaseChange` mapped into the fraction field by the coefficient algebra. This is the scalar extension of the rational alternating trace form in `HarrisHodgeInput`.

`tupleFrame` builds its frame from `tupleIsometry`. That isometry uses a normalized period form chosen from `normalizedPeriodForm`. The proof evaluates this form on the two frame vectors and rewrites by the pairing property of the isometry.

## Coherent duality and the trait fixed tuple

`coherentEmbeddedFrame` applies `tupleFrame` and `tupleFrame_pairing` with identical arguments. The input includes a period basis, a finite Dieudonné source with coherent duality and an embedding as above that respects $p$-adic scalars and Frobenius. The identification `weilTowerIso` is a Weil duality by `isWeilDual_weilTowerIso`. The polarization numerator supplies the polarized representative needed by `alternatingFrame_of_coherent`. The comparison of integral coefficients follows from `periodInteger_iff`. The resulting subtype pairs the integral frame with its pairing identity for this identification.

For a fixed tuple `t`, let $m>0$ and suppose $r=e_0 m$, with $e_0$ the Frobenius exponent of the residue field of the trait. `traitCrystalPairedFrame` gives such a frame of `traitTuple t` for a finite Dieudonné source `d` with coherent duality `w`. Its endomorphism `traitTupleFrobenius t` is definitionally `t.traitFrobenius` on the abelian scheme of `traitTuple t`.

`traitCrystalScale` is the image in the Witt fraction field of the Witt unit `periodUnit`, taken at the multiplier of the virtual isomorphism of the fixed tuple. `trait_period_pos` supplies the positivity of the period that this unit needs.

After substituting the period equation, the proof uses `exists_traitReduction` for the residue comparison and `VirtualTwist.exists_periodBasis` for the Witt period basis. Rewriting by `traitVirtualTwist_frobenius` puts that basis in terms of the actual trait Frobenius. The identity `virtualMultiplier_trait` converts its polarization formula to the one needed by `coherentEmbeddedFrame`.

## The frame at a crystalline comparison

Let `T` be a test datum at the Harris place, and let `crystal : CrystalComparison T.extension Z₀ (fixedPointDieudonne v) δ`. The equation `traitCMTriple_period` identifies the degree of `T.extension` with $e_0 m$. The primitive source equipped with its chosen coherent duality gives `fixedPointDieudonne v` by definition. The embedding `crystal.ι` satisfies the required conditions by `crystal.scalars`, `crystal.sigma` and `crystal.fixed`. Applying `traitCrystalPairedFrame` to these data gives `markingTupleFrame` as its first projection and `markingTupleFrame_pairing` as its second.

`markingTupleFrame_paired` exhibits a Weil identification with its `IsWeilDual` property and a unit scale. For the resulting frame $B$, the map $x \mapsto (B.\mathrm{frame}\,x).\mathrm{val}$ satisfies the identity of the `pairing` field of `VirtualDatum.CrystalFrame` at `crystal.ι`. The fields `B.left`, `B.phi` and `B.integral` give the action, Frobenius and integral membership equivalence for that same map. The separate module `HarrisKottwitzMarkingPosition` treats the binary position at `markingShift` for any such integral frame when the periods and level agree as in `MarkingPositionStatement`.
