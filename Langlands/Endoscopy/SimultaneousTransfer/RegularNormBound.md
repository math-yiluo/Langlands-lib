# Uniform strong support over regular source sets

For a norm datum $N$ and a fixed geometric target conjugator $a$, `NormData.targetCoordinate` sends a rational target $x$ to
$$a\,(x_{\bar F}(e')^{-1})\,a^{-1}.$$
If this coordinate times the chart origin $e'$ is strong, so is $x$, by twisted conjugacy. The purpose of these coordinates is to obtain compact **strong** representatives for the matching sums of Mœglin–Waldspurger I.2.4 in the regular support case of I.4.11(i).

## Compactness on the base target

Let $F$ be a characteristic-zero nonarchimedean local field. Assume connected reductive source and target with affine schemes locally of finite type, and finite geometric outer order of the source twist. `NormData.compact_near` gives, near any regular source point $p$, one compact subset of the strong locus containing rational twisted conjugates of all strong targets related to source points in that neighborhood. A finite subcover gives `compact_regular` for any compact set of regular source points.

* For `finite_coordinates`, use rational conjugacy finiteness of maximal tori and the placement argument of `NormBound` for each strong target. Extend each representative torus over the algebraic closure to a maximal torus and conjugate it into the pinned torus. This produces a finite list of fixed geometric conjugators, independent of the matching pair. Whenever such a coordinate of a rational conjugate lands in the pinned torus, `NormChart.conjugate_pinnedNorm` places it in the pinned parameter set of the given source class.
* By `RegularSlice.geometricStabilizer_near`, a compact identity neighborhood can be chosen so its intersection with the full rational twisted centralizer gives translations $up$ with the same geometric stabilizer as $p$. The intersection is compact since it is cut out by a continuous equality. By `SemisimpleModel.near`, every nearby rational class meets this translated slice. If the class has a strong match, its representative $up$ is regular by `NormData.model_of_strong_related`.
* Extend this compact part of the centralizer to geometric points endowed with the spectral norm topology. The finiteness of the parameter set at $p$ permits `NormChart.compact_pinnedNorm` to bound all the required pinned parameters by a compact set consisting of normalized strong norms. Each fixed coordinate map is a closed embedding by closedness of field extension on points and the group homeomorphisms used to translate and conjugate. The finite union of the compact preimages gives the desired rational bound inside the strong locus.

## Matching sums

For a locally constant compactly supported source test $f$ nonzero only at regular points, its nonzero set is closed and compact. Every nonzero row has a related pair meeting it by `LocalMatching.supported_match`. Apply `compact_regular` and `mem_projectedClass` to obtain a compact strong set meeting all those projected classes. Now `compactRows_of_projected` gives `LocalMatching.compactRows_regular` on the auxiliary rows. Under `SliceVariation`, `LocalMatching.transfer_regular` applies `transfer_compact` to give a single target test supported over the strong locus and satisfying every matching equation for this occurrence. The compact support argument itself needs no variation hypothesis. This result does not compare different occurrences or treat arbitrary singular support.
