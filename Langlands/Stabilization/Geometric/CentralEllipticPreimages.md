# Removing the central factor from an elliptic label

The central Jordan decomposition in Arthur, *A stable trace formula I*,
§1, (1.3), p. 19, and the grouping of elliptic terms in *A stable trace
formula III*, proof of Lemma 2.1, pp. 16–18, motivate the following
converse to transport of the extended elliptic sets. The proof uses the
basis definitions of those sets and applies at any level.

Let $p$ be a unipotent part and $t$ the chosen representative of a class
$z$ in the bounded rational centre modulo the given torus. Under
`CentralNormalization`, `CentralSources` and `ProperTransfers.Matches`,
every extended elliptic label over $tp$ is the translate by $z$ of an
extended elliptic label over the unipotent part. This holds for both
$\Delta^{\mathcal E}_{\rm ell}$ and $\Gamma^{\mathcal E}_{\rm ell}$.
Consequently translating a unipotent label preserves and reflects membership
in its extended elliptic set. The reflection gives precisely the range
implications in `InvariantDescent.unip` and `StableDescent.unip`.

`CentralSources` retains the proportionality of orbital evaluations from
`EllipticTransportInputs`. It requires the proper source compatibility for
bounded central points whenever the starting or ending part is unipotent.
Thus `CentralSources.forward` gives the forward hypotheses. For removal,
use the actual inverse $t^{-1}$, so the translations cancel on tests
independently of the representative chosen for $z^{-1}$.

First, an ordinary elliptic orbit can be translated back by $t^{-1}$.
It remains globally elliptic and its part becomes $p$. Translating its
label forward gives the original orbital label by proportionality and
linear independence in the part. For a proper image apply the source
hypothesis at $t^{-1}$ and use matching on both groups, evaluating at
translated tests. The second image must be nonzero since the original
basis vector is nonzero. It lies over $p$, and its forward translate is
proportional to the original vector, hence has the original label.

To pass to the full elliptic ranges, `coord_preimage` extends the assignment
of basis vectors linearly. Evaluation at each test shows that this map
translates the given vector. Every coordinate outside the assigned labels
vanishes on the image since its composite with this map vanishes on the
source basis. Apply this first to the inverse row of an ordinary elliptic
label and then to the transfer row of an extended elliptic label. The
entry equalities of `CentralEllipticRows` show that the preimage entries
are nonzero. This proves the two preimage results. Injectivity on
unipotent labels and forward transport give `translate_ΔEell_iff` and
`translate_ΓEell_iff`.
