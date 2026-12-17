# Local Tate–Nakayama duality for tori

`Langlands.Endoscopy.LocalDuality.torusDuality` proves
[`TorusDualityStatement`](TorusDuality.md). Let $T$ be a torus over a
nonarchimedean local field $F$, let $K$ be a separable closure and put
$\Gamma=\operatorname{Gal}(K/F)$. Write $D=X_*(T_K)$ and
$A=(D_\Gamma)_{\mathrm{tors}}$. The proof constructs the two isomorphisms
$$
 d\colon H^1(F,T)\simeq A,\qquad
 e_T\colon \pi_0(\widehat T^\Gamma)\simeq
 \operatorname{Hom}(H^1(F,T),\mathbb C^\times).
$$
The second is the duality used for the torus $J_a$ in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §1.6, (1.6.3), pp. 15–16
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

## Over a splitting field

The inner application of [`finiteTorusDuality`](FiniteTorusProof.md)
proves `FiniteTorusDuality` with all seven premises supplied. For a finite
Galois splitting field $E/F$ in $K$, put $G=\operatorname{Gal}(E/F)$.

* `finiteInvariantStatement` gives the fundamental class of invariant
  $1/[E:F]$ modulo $\mathbb Z$. `localTateClass` uses this invariant
  theorem to verify Tate's conditions on every subgroup of $G$.
* `finiteTensor` uses `freeTensorCup` and `normZeroCocycle` to identify
  the torsion coinvariants of $X_*(T_E)$ with the finite group
  $H^1(G,E^\times\otimes_{\mathbb Z}X_*(T_E))$ by an explicit cocycle.
  `torusSplitting` identifies this group with $H^1(F,T)$ by evaluation
  and inflation. Inverting both maps and extending cocharacters to $K$
  gives $d$.
* `exponentialCup` uses the same norm-zero calculation to evaluate the
  cup of the integral exponential boundary with the tensor cocycle, in
  that order. For each $\kappa\in\widehat T^\Gamma$ and $y\in H^1(F,T)$,
  the exponential of the local invariant is $\bar\kappa(d(y))$, where
  $\bar\kappa$ is the restriction to $A$ of the descended character.

## Independence, uniqueness and naturality

The outer application of [`torusDualityReduction`](TorusDualityReductionProof.md)
combines this result with [`torusCupDescent`](TorusCupDescent.md) and
[`componentDuality`](ComponentsProof.md). The reduction chooses a finite
Galois splitting field. Descent for the identity morphism shows that every
computation of `HasTorusValue` gives the value just obtained, even over a
different splitting field.

Restriction $[\kappa]\mapsto\bar\kappa$ identifies the component group
with the full character group of the finite group $A$. These characters
separate points, so their values determine $d$ uniquely. Precomposition
with $d$ gives $e_T$, uniquely determined by
$e_T([\kappa])(y)=\bar\kappa(d(y))$. This also gives finiteness of both
$H^1(F,T)$ and the component group.

For a morphism $f\colon T\to U$, descent identifies evaluation at a pulled
back dual point on $y$ with evaluation at the original point on $f_*y$.
Thus the unique map on components carrying fixed points to their pullbacks
is $c\mapsto e_T^{-1}(e_U(c)\circ f_*)$, as required by `TorusNaturalityAt`.
