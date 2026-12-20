# Aubert operators on smooth models and on packet labels

`LocalGroup.AubertModels` packages the data needed to pass from smooth terminal objects to the isomorphism classes used in `PacketTable`. The motivation is the signed Aubert character calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §4.4 (pp. 88–89), §5.4 (pp. 102–103) and Appendix B (pp. 161–164). This interface and its descent to classes are internal constructions.

For each admissible irreducible class $\pi$ one supplies an admissible irreducible smooth representation $S_\pi$, its intended support rank $d_\pi$, and two distributions on the same group. An isomorphism $S_\pi\simeq S_\sigma$ must imply $\pi=\sigma$. The fields alone do not identify the representations with the terminal objects of an Aubert complex, determine the ranks, or compute either distribution.

`dual` takes the class of $S_\pi$. The representative selected for this class is equivalent to $S_\pi$, so admissibility transfers by `isAdmissible_of_equiv`. Separation proves injectivity, and `theta_dual` uses invariance of the character under the underlying intertwining linear equivalence for the fixed Haar measure.

`Computes` asks for the inner distribution on tests supported on the distinguished subgroup and the outer distribution on tests vanishing there to agree with
$$
  (-1)^{d_\pi}\,\Theta_{S_\pi}.
$$
For rational points of a connected group the distinguished subgroup is the whole group. Under this precise subgroup hypothesis `Computes.of_connected` needs only the inner equality, since an outer test then vanishes pointwise and both sides are zero by linearity. No assertion of topological connectedness is involved.

`PacketTable.duality` uses one family of these data for all occurrences of the same group. It takes the outer distribution exactly for the full even orthogonal group and a component label outside the plus subgroup. In `virtual_of_computes`, the row's support condition gives the corresponding test restriction. For all other group kinds the distinguished subgroup is the whole group. Rewriting by `theta_dual` gives the virtual identity on the old labels, and `AubertFamily.virtual_of_models` applies the row calculation throughout the indicated range. The existence and the signed trace calculation for actual rational models are inputs to this passage.
