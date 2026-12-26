# Hyperspecial levels for the unramified group unit identity

This module records, in the charts of the simultaneous-transfer framework, the
integral structures that the unramified group unit identity of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.6.4 (p. 165), and Waldspurger, *L'endoscopie tordue n'est pas si tordue*,
§§4.4 and 4.8, place on the source and target levels. It defines two structures
and states no theorem.

Throughout, $F$ is a nonarchimedean local field with ring of integers
$\mathfrak o$. Models of type `Langlands.GroupScheme.IntegralModel 𝒪[F] F G`
are affine flat group schemes of finite type over $\mathfrak o$ with generic fibre
identified with the given group. `IsReductive` is the reductive group scheme of
SGA 3 (smooth, affine, with connected reductive geometric fibres), so the
integral points of a reductive model form a hyperspecial maximal compact
subgroup.

## The source level `SourceHyperspecial`

For a source chart `D : Source α` and a level `U : SourceLevel D`, a term of
`SourceHyperspecial U` consists of

* a model `model` of $G$ over $\mathfrak o$,
* a proof `reductive` that `model.group` is reductive,
* the equality `level` of the open subgroup `U.K` with `model.integralPoints`.

The twisted space is represented in the chart by the automorphism `α`, and
`U.preserves` says that `α` preserves `U.K`. At the chart origin $\gamma$,
the subspace $\tilde K=K\gamma=\gamma K$ therefore satisfies condition (a)
of the definition of a hyperspecial subspace in MW I.6.1 (p. 156).
The field `U.trivial` of the level (the character $\omega$ is trivial on $K$) is
the form of MW I.6.1 (3), Waldspurger §4.4 (H4), that the level carries.

The structure does not record condition (b) of MW I.6.1, the existence of a
pinned element of the twisted space over $F^{\mathrm{nr}}$ in $K^{\mathrm{nr}}\tilde K$.
MW I.6.1 (6), p. 157, shows that (b) follows from (a) when $p$ does not divide
the order of the cokernel of $X_*(T)\to X_*(T_{\mathrm{ad}})$. Waldspurger
§4.4 obtains the corresponding statement from (H1)–(H3). MW I.6.1 (2)
requires $G$ to be quasi-split over $F$ and split over an unramified extension.
The structure records a reductive model and has no separate fields for these
properties. Condition (4) concerns the twisted space and requires the existence
of a hyperspecial subspace satisfying both (a) and (b).

## The target level `TargetHyperspecial`

For an auxiliary chart `E : Auxiliary θ φ`, with central induced torus
`E.C`, inclusion `E.i : E.C → J` and projection `E.π : J → H` onto the
endoscopic group, stable data `S : Stable E` and a level
`V : AuxiliaryLevel S`, a term of `TargetHyperspecial V` consists of

* reductive models `endoscopic` of $H$, `auxiliary` of $J$ and `center` of
  $C$ (the fields `endoscopicReductive`, `auxiliaryReductive`,
  `centerReductive`),
* model morphisms `includeCenter : center.Hom auxiliary E.i` and
  `project : auxiliary.Hom endoscopic E.π` extending the two maps of `E`,
* the equality `level` of `V.L` with `auxiliary.integralPoints`,
* `preserves`, asserting that the twist `θ` of $H$ preserves `endoscopic.integralPoints`,
* `mass`, asserting that the stable Haar measure `S.dg` on $H(F)$ gives
  `endoscopic.integralPoints` mass one.

In Waldspurger §4.4 (H5)–(H7), the groups $H$ and $H_1$ are unramified
and pinnings defined over $F$ give the group schemes $K_H$ and $K_1$.
The structure records integral subgroups and preservation in the chosen
charts. In MW I.6.2 (pp. 157–158), the source pair $(K,\tilde K)$ determines
$(K',\tilde K')$ up to $G'_{\mathrm{ad}}(F)$-conjugacy. In the formula
$\tilde K'=K't'e'$, the element $e'$ comes from the source, so $K'$ alone
does not determine the coset. MW I.6.3 (p. 159) takes an auxiliary origin
above a point of $\tilde K'$. Identifying the chosen origins with this
construction requires a separate comparison with the source pair.
`TargetHyperspecial V` has no source parameter or such comparison.

Waldspurger §4.8 (p. 51) uses the unramified Haar measures on $G(F)$ and
$H(F)$, defined in §4.1 (p. 46) by hyperspecial volume one. `U.mass` and
`mass` record these volumes. `V.mass` normalizes the separate Hecke measure
`V.dj` on $J(F)$. MW I.6.4 (p. 165) specifies the two unit functions and
states their transfer identity with the normalized factor of I.6.3.

The structure records no condition on the $L$-embeddings, that the image of
$\hat\xi$ (resp. $\hat\xi_1$) contains $\hat H\rtimes I_F$ (Waldspurger (H5),
(H6) and MW I.6.2, I.6.3), and does not require the twisted torsor $H_{1,z}(F)$ to
meet $K_1(\mathfrak o^{\mathrm{nr}})$ ((H7)). The charts of the framework give
the groups with their twists as rational points over $F$, so these conditions
on the endoscopic datum and its cocycle do not appear as data of the levels.
