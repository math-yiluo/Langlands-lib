# The `SL₂` of a root of a simply connected group of rank one is the whole group: the proof

## Result

The theorem
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.rankOneRootSL2HomBijective`
proves
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.RankOneRootSL2HomBijectiveStatement.{u}`
at an arbitrary universe level `u`, with no further hypothesis. The statement is
in the module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverRankOne`.

Let \(k\) be a field, \(G\) a connected reductive group over \(k\) with a split
pinning `p`, and \(C \xrightarrow{\pi} D \xrightarrow{d} G\) a simply connected
cover of its derived group with a compatible pinning `q` of \(C\). Let `CD` be
Chevalley data on the based root datum of `q.pinning` and `M` a Chevalley model
over \(k\). If `π ≫ d` is an isomorphism and `q.pinning` has exactly two roots,
then for every root \(\alpha\) the homomorphism
`rootSL2Hom q M α : SL(2, k) →* rationalPoints G` is bijective.

## Proof

By definition, `rootSL2Hom q M α` is the composite of three homomorphisms:

1. `M.rootRankOne α : SL(2, k) →* rationalPoints M.H`, the rank-one
   homomorphism of the root \(\alpha\) in the Chevalley model. It sends the upper
   unitriangular matrix of parameter \(t\) to `M.steinbergX α t`, the lower one
   to `M.steinbergX (negIndex α) t` and \(\mathrm{diag}(a, a^{-1})\) to the
   coroot point `M.corootPt α a` (`rootRankOne_upper`, `rootRankOne_lower`,
   `rootRankOne_diag`).
2. The map of rational points induced by the isomorphism
   `(q.pinning.chevalleyIso M).groupIso` from the Chevalley model to \(C\).
3. `SplitReductiveCoverAssembly.derivedMap`, which is the map of rational points
   induced by `π ≫ d`.

The third map is bijective because `π ≫ d` is an isomorphism
(`rationalPoints.mapEquiv`). So the theorem reduces to
`RankOneRootSL2.pinned_rootRankOne_bijective`, applied to `q.pinning`. It says
that the composite of the first two maps is bijective for a simply connected
group with a split pinning that has exactly two roots. The cover \(C\) is simply
connected because it is part of a simply connected derived cover.

The rest of this section describes the proof of
`pinned_rootRankOne_bijective`. Let \(\alpha\) be a root and \(-\alpha\) the root
`negIndex α`. Since there are exactly two roots and \(-\alpha \neq \alpha\)
(`RootPairing.ne_neg`), every root is \(\alpha\) or \(-\alpha\).

### Injectivity

The isomorphism of step 2 is injective, so it suffices that
`M.rootRankOne α` is injective. First find a character \(\xi\) with
\(\langle \xi, \alpha^\vee\rangle = 1\) (`exists_pairing_coroot_eq_one`). Since
\(G\) is simply connected, the coroots span the cocharacter lattice
(`Langlands.GroupScheme.splitSimplyConnectedCorootSpan`). With two roots, the
coroots are \(\pm\alpha^\vee\), so \(n \mapsto n\alpha^\vee\) is an isomorphism
\(\mathbb{Z} \to Y\). It is injective because
\(\langle \alpha, \alpha^\vee\rangle = 2\) in the integer lattice. The perfect
pairing between characters and cocharacters (`P.toPerfPair`) realizes the
inverse isomorphism as pairing with \(\xi\).

For a positive root, `PinnedRankOne.rootRankOne_injective` in
`Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergProof` gives
injectivity from this pairing. Its proof uses the Borel subgroup to
exclude a kernel element with nonzero lower-left entry, via
`PinnedRankOne.eq_upper_mul_lower_mul_upper`. Weyl conjugation and
`PinnedRankOne.weyl_conj_lowerLeft` then force the upper-right entry to
vanish. A diagonal kernel element \(\mathrm{diag}(a,a^{-1})\) maps to the
coroot point of \(a\). Evaluating its torus character at \(\xi\) gives \(a=1\).

If \(\alpha\) is negative, \(-\alpha\) is positive and \(-\xi\) pairs to \(1\)
with \((-\alpha)^\vee=-\alpha^\vee\). Apply the same theorem to \(-\alpha\).
By `rootRankOne_opposite_of_isPos`, `M.rootRankOne α` is the composite of
`sl2Swap` followed by `M.rootRankOne (negIndex α)`. The map `sl2Swap` conjugates
by the permutation matrix \(\begin{pmatrix}0&1\\1&0\end{pmatrix}\), whose square
is the identity (`swapMat_mul_self`). Thus `sl2Swap` is an involution, and
the composite is injective (`RankOneRootSL2.rootRankOne_injective`).

### Surjectivity

The split pinning makes \(G\) quasi-split, and its torus is a maximal split
torus. By
`Langlands.GroupScheme.quasiSplitSimplyConnectedRootGenerationStatement_proof`,
the rational points of the relative root subgroups generate the rational points
of \(G\). By `relativeRootGeneratedSubgroup_le_iff`, it suffices that the range of
the composite contains the rational points of each relative root subgroup. The
relative roots are the roots of the pinning (`relativeRoots_eq_roots`), so they
are \(\alpha\) and \(-\alpha\). For a root \(j\), the root coordinate
equivalence `p.chevalleyRootCoordEquiv M j` writes a point \(y\) of its root
subgroup as the image of the Chevalley root point `M.rootPt j s` for some
\(s \in k\) (`chevalleyRootCoordEquiv_apply`). Since
`M.steinbergX j t = M.rootPt j (ε_j t)` and \(\varepsilon_j^2 = 1\)
(`signUnit_mul_self`), we have `M.steinbergX j (ε_j s) = M.rootPt j s`. So \(y\)
is the image of the upper unitriangular matrix of parameter
\(\varepsilon_\alpha s\) when \(j = \alpha\), and of the lower unitriangular
matrix of parameter \(\varepsilon_{-\alpha} s\) when \(j = -\alpha\).

## Relation to the source

R. Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups`, Chapter 3, Corollary 6 and the
exercise after it, printed p. 31 (PDF p. 44). There, Corollary 6 gives a
homomorphism \(\varphi_\alpha\) from \(\mathrm{SL}_2\) onto the subgroup
\(\langle X_\alpha, X_{-\alpha}\rangle\) generated by the root subgroups of
\(\alpha\) and \(-\alpha\). It sends the unitriangular matrices to
\(x_{\pm\alpha}(t)\) and \(\mathrm{diag}(t, t^{-1})\) to \(h_\alpha(t)\). Its
kernel is \(\{1\}\) or \(\{\pm 1\}\). The exercise says that \(\varphi_\alpha\) is
an isomorphism when the group is universal. Steinberg's proof obtains
\(\varphi_\alpha\) from representations of the rank-one Lie algebra, using that
\(\mathrm{SL}_2\) is universal.

The Lean proof takes `M.rootRankOne α` as \(\varphi_\alpha\). The simply connected
group has coroots spanning the cocharacter lattice, which supplies the
character used in the positive-root injectivity theorem. The involution
`sl2Swap` transfers that injectivity to the opposite root. In rank one
\(\langle X_\alpha, X_{-\alpha}\rangle\) is the whole group of rational
points by generation of the rational points of a quasi-split simply connected
group by its relative root subgroups (V. Platonov and A. Rapinchuk,
*Algebraic Groups and Number Theory*, 1994, §7.2, printed p. 406, registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory`). In the Library this
is `quasiSplitSimplyConnectedRootGenerationStatement_proof`.
