# A common splitting for the normalized local correspondence

`localCover` proves [LocalCoverStatement](LocalCover.md). It specializes Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Corollary 2.2.4 and Constructions 2.3.1, 2.3.3 and 2.7.1 (pp. 14–15, 21–22 and 37–38) to the local Weil projections of `Langlands.Endoscopy.TorusLLC.Statement`. The ordinary correspondence in that module is an explicit premise, and the bounded form of Lemma 2.2.1 remains a premise on each torus used.

For a fixed projection and reciprocity datum, `localCoverAt` combines the abelianization property with existence and uniqueness of the normalized correspondence to form `NormalizedFamily`. Applying `torusCover` to its ordinary correspondence proves the torus assertion. For the group assertion, [`geometricLift`](GeometricLiftProof.md) gives an admissible choice and a locally compact Hausdorff presentation for any such choice. It also supplies the auxiliary tori and the point and cocharacter diagrams under the corresponding ordinary naturality laws.

`commonCover` obtains naturality along the simply connected torus map from `NormalizedFamily.natural` by identifying the presentation map with the algebraic point map. It applies `quasiSplit` to fix the splitting $\sigma$ and both covers. For each second maximal torus, naturality of that same family on the three actual morphisms $i,r,t$ now supplies the hypotheses of `RealizesPreimage`.

The resulting diagram gives a lift by `RationalLiftAt`. In `sameSplitting`, its splitting $\tau$ equals $\sigma$ by extensionality. Both project to the presentation's torus map, and for every hypercocycle pair their two evaluations equal the ordinary character of the same corrected cocycle at the same point. This uses exactly the normalization in `IsTorusSplitting`. Substitution thus gives the lift and direct pushouts of Remark 2.7.2 for the previously fixed splitting.

For the nonarchimedean projection in characteristic zero, the ordinary premise supplies geometric reciprocity and its abelianization law, and `LocalFieldTopology.secondCountableTopology` supplies the countability condition. For the real and complex projections the ordinary premise gives the abelianization and normalized correspondences for the prescribed reciprocity data.

## Sources

T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
