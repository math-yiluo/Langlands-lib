# Regular branches along a proper family of norm diagrams

For one `LocalMatching`, `NormTrack δ p a` uses a family of regular
auxiliary points $\delta(t)$ and regular source points $p(t)$. Each
pair must admit [common conjugators](NormFamily.md) with the pair at $a$.
The conjugators may depend on $t$. Take $Z$ to be the full rational
centralizer of $p(a)$. It is the centralizer of every $p(t)$. The remaining
condition is joint properness of
$$
(t,Zg)\longmapsto(t,g^{-1}p(t)\alpha(g)).
$$
This construction is a sufficient criterion for the regular matching
sums of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4 pp. 34–35, in the setting of I.4.11–12 pp. 98–99
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

`NormTrack.continuous` evaluates the proper map at the identity coset.
For `continuous_det`, the central model represents the same fixed subgroup
at every parameter. By `fixedTangent` the kernel of the displacement on
the Lie algebra is therefore constant. The determinant construction of
[StableDiscriminant](StableDiscriminant.md) on a single quotient space
now gives continuity of the moving determinant. In characteristic zero,
semisimplicity and finite geometric outer order give nonvanishing. The
[full orbital measure](NormVolume.md) is the same for every parameter,
so `NormTrack.fullTrack` obtains all the data for [`Source.FullTrack`](FullTrack.md).

`NormTrack.pair` uses the given equations and geometric regularity to
produce an actual matching pair for every $t$. `branchOfNormPatch` applies
[representative enumeration](RepresentativePatch.md) and the
[relative factor criterion](FactorVariation.md) to these pairs. It requires
a compact separated patch, tracks through its central representatives
belonging to the selected sets nearby, continuity of the auxiliary row at
$a$, and variation data for the relative factor on each track. It constructs
a `LocalMatching.Branch` over a locally compact Hausdorff parameter space.
Existence of such families and variation data is a separate question.
