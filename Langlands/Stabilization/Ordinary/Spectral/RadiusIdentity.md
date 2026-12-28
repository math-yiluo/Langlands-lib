# One radius and the two discrete spectral identities

This comparison uses the radius in Arthur, *A stable trace formula I*, §3, (3.5), pp. 39–40, on the common normalized adelic spectrum of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.7–11, pp. 1216–1219. The two conclusions for all nonnegative radii correspond to X.8.1 (2) and (1), p. 1241, respectively.

## The equality at a prescribed radius

`FixedRadius.Identity B N d t` uses `Global.HeckeRegroup.piece` on the left, definitionally the same sum as `FixedRadius.trace`. For $V$ containing the ramification, $f$ with outside units and matching tests $g_j$ for all contributing data it reads

$$
\sum_{r(\nu)=t}\operatorname{tr}_\nu(d,f)
=\sum_{j\in B.E(V)} B.\mathrm{weight}(j)
 \sum_{r(d_j(\xi))=t}\operatorname{tr}_{\xi}(b_j,g_j).
$$

Here $b_j$ is the stable source family, $d_j$ the transfer of infinitesimal labels and $r$ the target imaginary size. The finite sum `endoscopic` uses a subtype to index tests on different groups. The weights are the MW global coefficients. The condition is imposed for all matching lifts.

## Comparison

Assume `B.Inputs N`, including comparison for individual source pairs, stable induction, coherence, bounds and level support. `formula` evaluates `endoscopic` as the radius trace of `B.coefficients`. The level sum theorem gives the finite sum over data at each $\nu$. The absolute convergence of each series of traces restricts to the fibre, so the sum over data passes outside. `on_match` then gives each source expression. For `identity_iff`, any test admits an outside-unit level, and `adelicDiscreteDecomposition` supplies simultaneous lifts there. Thus the test equality is equivalent to equality of the two radius distributions.

Assume also semi-finiteness of $d$. The implication `Identity.at_pair` uses separating peaks on the full test space. Character determination on projected families gives all coefficients at radius $t$, so projecting to $(\nu,c^V)$ at this radius gives the expression `B.atPair`. Conversely `of_pairs` sums over spherical characters using `adelicUnitSum`, then over $\nu$ on this radius. This direction requires no peaks.

`spectral_iff` uses nonnegativity of the imaginary size to recover `B.SpectralIdentity d` from all nonnegative radii and conversely. `distribution_iff` uses `Global.heckeRegroup` to sum over these radii and obtains $\operatorname{tr} d=B.\mathrm{distribution}$. For its converse, character determination on the whole spectrum gives $d=B.\mathrm{coefficients}$.

These are equivalences for a given adelic family, valid also with twist. In the ordinary application one must identify $d$ with the ordinary discrete coefficients on compatible central and test spaces, take an exhaustive family including the principal datum, and identify the transfer normalizations and global factors. Replacing the transported radius by a source radius requires the compatibility in `source_radius`. The comparison itself does not construct these realizations or assert the vanishing of the discrete difference.
