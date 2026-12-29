# Induction in stages and its formula on smooth functions

For $H\xrightarrow{\kappa} L\xrightarrow{\iota} G$, let $D=(U,V)$ and
$E=(X,Y)$ be the pairs for the two steps, with $D$ in $G$ and $E$ in $L$.
Write $F_\iota$ for `functions ι`, with right translation by $G$.
Assume all three groups are Hausdorff profinite and have invertible
pro-order in a field $k$. In `Langlands.Parahoric.Coefficients`,
`stagesInd D E hG hL hH` is a natural isomorphism

$$
  i_D i_E \simeq i_{D.\mathrm{stages}\ E}.
$$

It applies in particular to two genuine Iwahori decompositions.
The groups may also be related by arbitrary continuous Levi homomorphisms
with the normalization data in `Pair`. No splitting field or invariant
inner product enters the calculation.

## Construction and computation

The functor `ind D hG` is the image of `standard D hG` on $F_\iota$.
On $f$ the value at $g$ is evaluation at $1$ of
$e_Ue_V(\rho(g)f)$, with $\rho$ the right translation action.
`stagesInd` applies uniqueness of right adjoints to `stagesRes` and
`rightAdj`. Its maps on the actual subspaces of functions are

$$
  x\longmapsto [g\mapsto x(g)(1)],\qquad
  y\longmapsto [g\mapsto (l\mapsto y(\iota(l)g))].
$$

For `stagesInd_apply`, the mate formula `rightAdj_apply` reduces evaluation
at $g$ to the composite counit on the projected translate.
`stagesRes_inv_project` turns that projection into two successive ones.
After `project_natural`, `rightCounit_apply` twice gives the first
formula. The equivariance $x(\iota(l)g)=l\cdot x(g)$ and right translation
on the inner functions give the second formula (`stagesInd_inv_apply`).

For $M$ in `S k H`, `stagesOnto` starts with the whole smooth space
$F_{\iota\kappa}M$. It forms the function of $g$ whose value is the image
under the inner standard map of $l\mapsto f(\iota(l)g)$, then maps that
function to the outer induction image. Both steps use `coeff` followed by
`onto`. The identity `stagesOnto_apply` follows by applying `standard_natural`
at each step and `stages_op` on $F_{\iota\kappa}M$. It only uses invertible
pro-order for $G,L$. On underlying vectors the key product is
$e_{\iota(X)}e_{\iota(Y)}e_Ue_V=e_{U\iota(X)}e_{\iota(Y)V}$.
With all three pro-order hypotheses, `stagesInd_onto` identifies this map
followed by the comparison with the single map onto the standard image.
`stagesInd_inv_onto` gives the reverse equality. Surjectivity of the single
image map now implies `stagesOnto_surjective`.

## Sources and scope

* T. Crisp, E. Meir and U. Onn, *A variant of Harish-Chandra functors*,
  `crisp-meir-onn-1607-04486-v1`, SHA-256
  `4de74d03cd00c4820952da07639e97b5d0e21ed7149022e0b69ed482ea7307ac`,
  §2.1 pp. 5–6, Observation 2.2(2) p. 6, Definition 2.7 and (2.9) p. 8,
  Theorem 2.15(7) p. 10 with proof p. 12. They work over the complex numbers
  and state the comparison for nested virtual decompositions. The bimodule
  proof commutes the $X$ and $V$ factors. Here the proof passes through
  restriction, where the middle factors to commute are $\iota(Y)$ and $U$.
* J.-F. Dat, *Finitude pour les représentations lisses de groupes p-adiques*,
  `dat-math-0607405-v1`, SHA-256
  `038dcd95dabd0c83a9e1ccd32e179e1f037a65dddbedf652a36cd5e803b6c49b`,
  Proposition 2.2 p. 4, §2.5, Corollaire 2.6, Lemme 2.8 and Corollaire 2.9
  pp. 6–8. Dat's functor comparisons use a genuine product, a pro-$p$
  subgroup $UL^\dagger V$ with $L^\dagger$ open normal in $L$, and compatible
  decompositions for the change of factors. Here transitivity uses the
  right adjunction for the specified order. No change of decomposition or
  comparison with the opposite order is used.
