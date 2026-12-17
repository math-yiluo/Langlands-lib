# The centralizer of the preimage torus: proof

This module proves `PreimageTorusCentralizerStatement` (stated in
[`AlgebraicFundamentalGroupPreimageCentralizer`](AlgebraicFundamentalGroupPreimageCentralizer.md))
as the theorem `preimageTorusCentralizer`. The notation is that of the statement: a
connected reductive group $G$ over a field $k$, and a `Choice k G` `a` consisting of a
maximal torus $T\subseteq G$ (`a.inclusion`), the derived subgroup $D\subseteq G$
(`a.derivedInclusion`), a simply connected central cover $\pi : G_{\mathrm{sc}}\to D$
(`a.covering`), and the full inverse image $U = G_{\mathrm{sc}}\times_G T$
(`a.scTorus`, with first projection `a.scInclusion`).

All centralizers are the all-test-scheme centralizers `torusCentralizer` of
[`TorusCentralizer`](Rational/TorusCentralizer.md): a point $g\in G(X)$ lies in the
centralizer of $h : H\to G$ when, for every $V\to X$ and every $t\in H(V)$, $g$ and
$h(t)$ commute in $G(V)$ (`mem_torusCentralizer`).

## Main reduction

`preimageTorusCentralizer` rewrites with `torusCentralizer_scInclusion_eq`, which
says that the centralizer of the composite $U\to G_{\mathrm{sc}}\to D\to G$ equals
the centralizer of $T\to G$, and then applies `maximalTorusCentralizer`
([`MaximalTorusCentralizerProof`](Absolute/MaximalTorusCentralizerProof.md)), the
Library's proof of `MaximalTorusCentralizerStatement`: the centralizer of a
maximal torus of a connected reductive group is the torus (Milne, *Algebraic
Groups* (2017), Corollary 17.84).

## Testing commutation on an fpqc cover

`commute_of_fpqc` is a general lemma over any base scheme $S$. Let
$q : P\to Q$ be a quasi-compact, flat, surjective morphism over $S$,
$h : Q\to G$ a morphism to a group scheme, and $g\in G(X)$. If $g$ (pulled back
along any $V\to X$) commutes with $h(q(r))$ for every point $r$ of $P$, then $g$
commutes with $h(s)$ for every point $s$ of $Q$. The proof forms
$W = V\times_Q P$; its projection $w : W\to V$ is a base change of $q$, hence
quasi-compact, flat and surjective, hence an epimorphism of schemes over $S$.
On $W$ the point $s\circ w$ equals $q\circ r$ for the second projection $r$, so the
hypothesis gives the commutation after composing with $w$, and cancelling the
epimorphism $w$ gives it on $V$.

## The equality of centralizers

`torusCentralizer_scInclusion_eq` proves the two inclusions.

*Centralizer of $T$ ⊆ centralizer of $U$.* The composite $U\to G$ factors through
$T$ by the pullback square defining $U$ (`subgroupIntersection_condition`), so
every point of the image of $U$ is a point of $T$, and a point commuting with all
points of $T$ commutes with it.

*Centralizer of $U$ ⊆ centralizer of $T$.* This uses two fpqc covers and
`commute_of_fpqc` twice.

1. `reductiveCentralDerivedProduct`
   ([`CentralDerivedProductStatement`](Reductive/CentralDerivedProductStatement.md))
   gives a torus $Z$ with a closed central embedding $i_Z : Z\to G$ and a derived
   subgroup $D_0$ such that multiplication $Z\times D_0\to G$ is an epimorphism.
   Both $D_0$ and $D$ represent the derived subgroup functor, so there is an
   isomorphism $D_0\cong D$ over $G$ (`isoOfIsRepresentedBy`), so multiplication $Z\times D\to G$ is an epimorphism
   too. Then `isCentralFppfCover_centralProduct`
   ([`CoverPreimageCentralProduct`](SimplyConnected/CoverPreimageCentralProduct.md))
   makes the central product $Z\times D\to G$ a central fppf cover.
2. Since $Z$ is a torus commuting with $T$, the maximal torus $T$ contains it:
   `IsMaximalTorus.exists_factor_of_commute`
   ([`CoverPreimageToolkit`](SimplyConnected/CoverPreimageToolkit.md)) gives
   $f : Z\to T$ with $i_Z = (T\hookrightarrow G)\circ f$, and $f$ is central in $T$
   (`isCentral_of_comp_mono`). By `isCentralFppfCover_restrictedProduct`, the
   restricted product $Z\times (D\cap T)\to T$, $(z,x)\mapsto f(z)\,x$
   (`restrictedProduct`), is again a central fppf cover. In particular it is
   quasi-compact, flat and surjective.
3. The projection $\mathrm{pr} : U\to D\cap T$ is the morphism to the pullback
   $D\cap T = D\times_G T$ (`subgroupIntersection_isPullback`) induced by
   $\pi\circ(U\to G_{\mathrm{sc}})$ and $U\to T$. The square
   $$\begin{array}{ccc} U & \to & G_{\mathrm{sc}}\\ \downarrow\mathrm{pr} & & \downarrow\pi\\ D\cap T & \to & D\end{array}$$
   is a pullback of schemes. This follows from `IsPullback.of_bot`, because pasting
   it with the pullback square of $D\cap T$ over $T\to G$ gives the pullback square
   of $U$ (`subgroupIntersection_isPullback_scheme`). Hence $\mathrm{pr}$ is a base
   change of the central isogeny $\pi$. Since $\pi$ is finite, flat and surjective,
   $\mathrm{pr}$ is quasi-compact, flat and surjective
   (`MorphismProperty.of_isPullback`).

Now let $g$ commute with the image of $U$. By `commute_of_fpqc` along the
restricted product, it suffices to show that $g$ commutes with $f(z)\,x$ for
every point $(z,x)$ of $Z\times (D\cap T)$. The factor $f(z)$ is central in $G$.
For the factor $x$ (a point of $D\cap T$, viewed in $G$), `commute_of_fpqc`
along $\mathrm{pr}$ reduces to points of the form $\mathrm{pr}(u)$ with $u$ a
point of $U$. The image of $\mathrm{pr}(u)$ in $G$ equals the image of $u$ under
$U\to G_{\mathrm{sc}}\to D\to G$, and $g$ commutes with that by hypothesis.

## Lean remarks

The type of `a.scTorus` is a semireducible definition whose underlying group
scheme is `subgroupIntersection (a.covering ≫ a.derivedInclusion) a.inclusion`.
`torusCentralizer_scInclusion_eq` therefore runs under
`set_option backward.isDefEq.respectTransparency false`, so that implicit
arguments mentioning the two forms are unified by unfolding the definition.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
