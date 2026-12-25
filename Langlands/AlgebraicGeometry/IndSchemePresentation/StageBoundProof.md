# Uniform bounds from sequences

`Langlands.IndSchemePresentation.stageBound` proves `StageBoundStatement`
from `Langlands.AlgebraicGeometry.IndSchemePresentation.StageBound`.
The criterion is a general observation about sequential presentations,
motivated by the need to bound families of lattice translations in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.4. The proof splits
into three private lemmas in the namespace
`Langlands.IndSchemePresentation.StageBound`.

**A single stage interpolates** (`interpolate`). Suppose a sequence in
$F(K)$ comes from stage $n$, which is quasi-compact over $K$ because the
presentation is of finite type. Finitely many members of the standard
affine cover of the stage cover it. By the pigeonhole principle
(`Finite.exists_infinite_fiber`) an infinite set of indices has its
chosen stage points in one affine open $U=\operatorname{Spec} A$;
enumerating that set in increasing order (`Nat.nth`) gives the strictly
increasing $\varphi$. Each selected $K$-point factors through the open
immersion $U\to X_n$ (`IsOpenImmersion.lift`), since
$\operatorname{Spec} K$ has a single point and its image lies in $U$.
Every such lift is a morphism over $\operatorname{Spec} K$. The resulting homomorphisms $A\to K$ combine,
by `AlgHom.pi`, into one homomorphism $A\to\prod_{i\in\mathbb N} K$,
whose composite with the $i$-th projection is the $i$-th of them. The
corresponding point of $U$, composed into the stage, gives the required
point of $F(\prod_i K)$ by the naturality field `natural` of the
presentation.

**Interpolation forces a bound** (`bound`). If $T$ has no stage bound,
choose $x_i\in T$ outside stage $i$. Any point $p$ over the product ring
comes from some stage $m$ (the field `exhaustive`), so by naturality its
$m$-th evaluation lies in the image of stage $m$. The stage images
increase with the index, by the field `compatible`, and
$m\le\varphi(m)$ for strictly increasing $\varphi$, so this evaluation
lies in the image of stage $\varphi(m)$. Hence it is not
$x_{\varphi(m)}$, and $T$ does not interpolate.

**Finiteness across components** (`finite`). A stage is locally of finite
type and quasi-compact over the field $K$, hence a Noetherian scheme. Its
rational points carry the topology induced from its underlying space, so
they form a Noetherian space, in which every subset is compact. The map
from the rational points of stage $n$ to $F(K)$ is continuous for the
final topology `geometricTopology`, so a subset $T$ of the image of stage
$n$ is compact. Connected components of $F(K)$ are open by
`Langlands.IndSchemePresentation.geometricComponents` from
`Langlands.AlgebraicGeometry.IndSchemeComponentsProof`. A finite
subcover of $T$ by the components of its points, each meeting $T$ in at
most one point, shows that $T$ is finite.

`stageBound` assembles the equivalence from `interpolate` and `bound`,
and the finiteness assertion from `finite`.
