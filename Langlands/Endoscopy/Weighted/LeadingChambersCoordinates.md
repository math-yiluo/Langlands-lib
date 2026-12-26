# Characters and height coordinates at a leading centralizer

The comparison of rational chambers in `LeadingChambers` uses a common Euclidean embedding even though the two rational groups in a single field can have different split ranks. The height identities in `CentralizerChambers` and `LeadingFan.Pair` are the motivation for the following construction. It works with a given aligned centralizer, and for the face comparison it assumes the face parabolics and their compatible Levi map.

## Evaluation and restriction

For inherited data $Y$ with Levi $M$ of roots $S$, `Inherited.evalVector` evaluates an arbitrary real cocharacter vector $v$ after orthogonal projection onto `t.flat e S`. Applying `Inherited.coord` recovers the projection, since the original `Chart.eval` is bijective on the flat.

For the evaluation and height comparisons throughout this page assume `ht : t.Invariant e`. This additional hypothesis says that the Weyl group of the ambient root set and the descent operators act isometrically on the real cocharacter space. The lemma `evalVector_apply` identifies its value on a rational character $\chi$ with evaluation of $e(v)$ on the rational image of the torus restriction of $\chi$. Indeed the lattice character is fixed by the reflections in $S$ and by the descent operators, by `Chart.reflection_character` and `Chart.Restricts.weight_restrict`. By metric invariance the vector dual to this functional is fixed as well and lies in `t.flat e S`. Its pairing with $v$ is therefore unchanged by projection, as formalized by `Transport.eval_orthogonalProjection`.

For a parabolic `J` with Levi roots $U$, `Parabolic.evalVector_comp` uses `J.retains.character` to identify the two lattice characters. Restriction to `J.L` then amounts to projecting $v$ onto `t.flat e U` before evaluation. Injectivity on that flat makes the coordinates of the kernel orthogonal to `t.inside e U` (`coord_mem_orthogonal`). For a chamber lying in `J`, the perpendicular difference in `Parabolic.FaceData.height` characterizes the projection of the chamber vector. This gives `height_eq_chamber_comp`, the equality of the parabolic height with the chamber height restricted along `J.j`.

## Two Levi comparisons

`Centralized.Aligned.levi_restricts` cancels the inclusion of the recharted $M$ from the commuting square for the centralizer. The resulting restriction of charts identifies the lattice character of $\chi$ with that of its restriction along `H.i`. Recharting preserves the pinning and the lattice identification. Thus `eval_comp` gives `Y.evalVector` on the centralizer vector.

The same argument applies to a pair `J,K` of face parabolics with Levi roots $U$ and $U\cap T$, where $T$ is the centralizer root set. Given a Levi map $m$ satisfying `m ≫ J.l = K.l ≫ H.j`, `face_restricts` uses the image of the aligning element in `J.L` to rechart this Levi. For vectors $v,v'$ in the respective fixed central flats, `evalVector_sub_comp` shows that `Y.evalVector` of $v-v'$ restricts to the difference of the first evaluation and the second evaluation pulled back along $m$.

## Coordinates in the common apartment

`coord_evalVector_eq` characterizes the coordinates by scalar products against `t.inside e S`. For a `LeadingFan` the isometry fixes that flat in the sense of `LeadingFan.fixes`. Consequently a centralizer vector and its embedded image have identical scalar products against the flat (`inner_embedding_of_mem`). In `coord_restrict` this turns the character comparison for $M$ into orthogonal projection of the embedded centralizer coordinates. In `exists_lift` it gives exactly the vector `LeadingFan.κ` for the lift just constructed, with the equality taken in the ambient fixed apartment.
