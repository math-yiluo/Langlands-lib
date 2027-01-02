# Extending a prescribed isomorphism along the counit

`Langlands.CategoryTheory.AdjunctionLift.counitDescent` proves
[`CounitDescentStatement`](CounitDescent.md). Let $i:B\to A$ have right
adjoint $r$ with counit $\varepsilon$, and fix $F,E:A\to Z$ and
$\gamma:Fi\simeq Ei$. We compose right to left. The argument uses only
the categorical hypotheses of the statement, with $Z$ arbitrary.

## Testing naturality

For $f:iY\to iW$ let $g:Y\to riW$ be its adjunct. Then
$f=\varepsilon_{iW}\circ i(g)$. The naturality square for $i(g)$
already commutes because $\gamma$ is natural on $B$. If the square for
$\varepsilon_{iW}$ also commutes, composing the squares proves naturality
for $f$. Conversely, $\varepsilon_{iW}$ itself is a map between induced
objects. This proves `naturalOnImage_iff_counit` for any adjunction.

## Constructing the extension

Suppose `NaturalOnImage γ` holds. Faithfulness of $r$ makes every
$\varepsilon_X$ epic, and `IsRegularEpiCategory A` makes it regular.
Mathlib's `LiftLeftAdjoint.counitCoequalizes` therefore presents $X$ as
the coequalizer of $ir(\varepsilon_X)$ and $\varepsilon_{irX}$ in the diagram

$$
 irirX \rightrightarrows irX \xrightarrow{\varepsilon_X} X.
$$

Since $F$ preserves coequalizers, `isColimitCoforkMapOfIsColimit` gives
the corresponding presentation of $FX$. In particular $F(\varepsilon_X)$
is epic. The map $E(\varepsilon_X)\circ\gamma_{rX}$ coequalizes the two
mapped arrows. Indeed, both arrows in the original pair are between
induced objects. Moving $\gamma$ past each by `NaturalOnImage` reduces
the equality to counit naturality at $\varepsilon_X$. In `descend_component`,
`Cofork.IsColimit.desc'` gives $b_X:FX\to EX$ with

$$
 b_X\circ F(\varepsilon_X)=E(\varepsilon_X)\circ\gamma_{rX}.
$$

For $f:X\to Y$, precompose $b_Y\circ F(f)$ and $E(f)\circ b_X$ with
$F(\varepsilon_X)$. The displayed equation, counit naturality at $f$
and naturality of $\gamma$ at $r(f)$ identify both composites with
$E(f\circ\varepsilon_X)\circ\gamma_{rX}$. Cancellation gives naturality
of $b$. At $X=iW$ the counit test and the same cancellation give
$b_{iW}=\gamma_W$. This proves `extend_hom`.

## Invertibility and uniqueness

For any two transformations $s,t:F\to E$ agreeing on induced objects,
naturality at $\varepsilon_X$ makes $s_X$ and $t_X$ agree after
precomposition with $F(\varepsilon_X)$. Thus `hom_ext_on_image` gives
$s=t$, using preservation of coequalizers by $F$ alone.

The naturality squares for $\gamma$ also give the squares for its inverse
by cancellation. Since $E$ preserves coequalizers, the construction
extends $\gamma^{-1}$ as well. Both composites restrict to identities,
so `hom_ext_on_image` makes them identities everywhere. The same lemma
identifies the forward maps of any two extensions, proving
`NaturalOnImage.existsUnique_extension`. Conversely, naturality of any
extension at $f:iY\to iW$ gives precisely the required square for
$\gamma$.
