# Simple reflections of a chart inherited from word vectors of an ambient chart

Let $C$ be a chart on the roots $R$ that is normalized by words $w$ on a larger
root set (`Chart.NormalizedBy`). That is, there are an ambient chart $M$ with
`M.FromWords w` and a closed subgroup inclusion $j:C.G\to M.G$ with
`M.Restricts C h j`. Assume the order of the Weyl group of $C$ is invertible in
the residue field. Then `Chart.reflectionScaling_of_normalizedBy` proves
`Chart.ReflectionScaling C m` for every family $m$ of Kostant root maps with
unit coefficients for the pinning of $C$. The simple lifts of $C$ carry its raw
root vectors to signed multiples $\pm c^{-\langle l,j^\vee\rangle}$ of the raw
root vectors of the reflected roots. Here $e_j=c\,X_j$ relates the pinned and
raw vectors of the simple root $j$. This is the hypothesis used by
`leadingAbsolute_of_reflectionScaling` in `NormalizedWordScaling`.

Mathematically, the ambient Chevalley structure, restricted to a subgroup of
maximal rank, has root vectors whose valuations are an affine function of the
root. The module proves this for pinned split groups, as follows.

## The pinned statement

`PinnedRankOne.adjoint_simpleLift_eq` is stated for split groups over a field
$k$ with $2\ne0$ that contains some $y$ with $y\ne0$ and $1+y\ne0$. It uses
the following data.

- A monomorphism $J:G'\to G$ of pinned groups, given on the tori by an
  isomorphism $e$.
- Nonzero weight vectors $X_r$ for the roots $r$ of $G'$, with $dJ(X_r)$ equal
  to the word vector $\operatorname{Ad}(n_{\mathrm{word}(r)})\,e_{\mathrm{start}(r)}$
  of the Kostant maps $m$ of $G$.
- A simple root $j_0$ of $G'$ and a unit $c$ with $e'_{j_0}=c\,X_{j_0}$.

Then for every root $r$ there is a sign $\varepsilon$ with
$\operatorname{Ad}(n'_{j_0})X_r=\varepsilon\,c^{-\langle r,j_0^\vee\rangle}X_{s_{j_0}r}$.

Proof. Let $N$ be the product of the word points along the word of $j_0$
(`wordProd`). It normalizes the torus of $G$ (`wordProd_normalizes`), and its
value is the product of simple lifts (`constantPoint_wordProd`). Put
$A=J$ followed by conjugation by $N^{-1}$.

1. $A$ is again given on the tori by an isomorphism $\Phi$. Its differential
   sends $e'_{j_0}$ to $c\,e_i$, where $i$ is the starting simple root of the
   word of $j_0$. Weight spaces move through $\Phi$
   (`mem_weightSpace_of_iso`). A nonzero vector has only one weight
   (`PinnedWord.eq_of_mem_weightSpace`), so $\Phi$ pulls $\alpha_i$ back to
   $\alpha_{j_0}$.
2. For every root $s$, $dA(X_s)=\pm$ the word vector along the reversed word of
   $j_0$ followed by the word of $s$. Indeed, the word of $j_0$ followed by its
   reverse is the identity in the Weyl group (`simpleWord_append_reverse`).
   `PinnedWordSign.pinnedWordSign` therefore relates the word vector along the
   concatenation to $dJ(X_s)$ by a sign. Then cancel $\operatorname{Ad}(N)$.
3. By `weylPoint_comp_eq` of `PinnedRankOneTransport`, $A$ sends the simple
   lift of $j_0$ to $i^\vee(c)$ times the simple lift of $i$. Both simple lifts
   are Weyl points because $2\ne0$ (`PinnedWord.simpleLift_eq`). Hence
   $dA(\operatorname{Ad}(n'_{j_0})X_r)$ is $\pm\operatorname{Ad}(i^\vee(c))$
   applied to a word vector $U$ along $i$ followed by the word of step 2.
4. The value $i^\vee(c)$ is a torus point, which acts on weight vectors by
   characters (`adjoint_torusPoint`, `constantPoint_cocharacterPointAt`). So
   $U$ lies in the weight space of $dA(X_{s_{j_0}r})$. Both are nonzero word
   vectors there, and `pinnedWordSign` relates them by a sign.
5. By `cocharacterPointAt_comp_eq`, $i^\vee(c)$ is the image under $A$ of
   $j_0^\vee(c)$. By naturality of the adjoint action, its action on
   $dA(X_{s_{j_0}r})$ is $dA$ of the action of $j_0^\vee(c)$ on
   $X_{s_{j_0}r}$. That action is multiplication by
   $c^{\langle s_{j_0}r,j_0^\vee\rangle}=c^{-\langle r,j_0^\vee\rangle}$
   (`characterValue_unitPoint` and `IsRootDatumOf`). Since $A$ is a
   monomorphism, $dA$ is injective, and the identity holds before applying
   $dA$.

## From the chart to the pinned statement

- `Chart.Restricts.exists_torusIso` proves the following. The ambient chart
  torus factors through the base change of $j$ as the chart torus of $C$ after
  an isomorphism of pinned tori. The torus of $C$ lifts to the subgroup as a
  maximal split torus (`Chart.Subsystem.torusLift`, through
  `Chart.Restricts.subsystem`). Comparing rational points, it factors through
  the maximal split torus of $C$
  (`IsMaximalSplitTorus.exists_factor_of_rationalPoints`), and maximality makes
  the factor an isomorphism.
- `Chart.Restricts.placement` is the resulting `Chart.Placement` of $C$'s own
  pinning and conjugator. `placement_square` gives the torus square of its
  pinned map.
- `Chart.Restricts.pinnedMap_raw` shows that the pinned map carries the raw
  root vector of $C$ at $a$ to the raw root vector of $M$ at $a$. It uses
  `Chart.Restricts.map_root` from `FacetSubsystemTransportProof` for the
  corresponding geometric vectors and cancels the change of frame.

`Chart.reflectionScaling_of_normalizedBy` applies the pinned statement to the
pinned map of this placement. The vectors are the raw root vectors of $C$, and
the words are those of `M.FromWords w`. The field is the separable closure,
which is infinite (`infinite_of_isSepClosed`). $2\ne0$ follows from the
invertibility of the order of the Weyl group (`PinnedOrbit.two_ne_zero`). The
signed factor $\theta=\varepsilon\,c^{-\langle l,j^\vee\rangle}$ satisfies
$\theta\,c^{\langle l,j^\vee\rangle}=\varepsilon$, and $\varepsilon^2=1$ forces
valuation zero.
