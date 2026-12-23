# The normalized fixed torus on a completed disc, on points

The module `Langlands.Ngo.Hitchin.CameralDiscFixedApply` defines the equivariant extension
`SplitComponent.discFixedPointLift` of the character of a point of $J^\flat$ and describes
the isomorphism `SplitComponent.discFixedPointIso` (module
`Langlands.Ngo.Hitchin.CameralDiscFixed`) on algebra points through it.

## The formula

Let $Z$ be the normalization of the split cameral cover, $Z_0 \subset Z$ the marked
component with stabilizer $L_2$, $b_0$ a $k[[t]]$-point of the curve family and
$f : \operatorname{Spec} \tilde B_\gamma \to Z$ the Weyl equivariant map from the normalized
cameral algebra that enters `discFixedPointIso` together with the induced presentations `hc`
and `hn`. For a $k[[t]]$-algebra $A'$, write $C$ for the cover algebra of $Z$ over $b_0$
(`coverAlgebra (A.ν ≫ (splitCameralCover X P π a).hom) b₀`) and $C_0$ for that of $Z_0$.

A point $x$ of the base change of $J^\flat$ = `Q.fixedGroup (A.fixedAction δ E U b)` over
$A'$ has, through `coverFixedPointIso`, an $L_2$-equivariant character
$c(x) : M \to (C_0 \otimes A')^\times$. Let
$\chi : M \to (C \otimes A')^\times$ be any $W \rtimes D$-equivariant character
(`FixedWeil.points (coverAction …) (contragredient R.toPerfPair (cameralRepresentation δ)) A'`)
whose restriction along $C \to C_0$ (`coverRestrict … (discComponentMap A b₀) …`) is $c(x)$.
Then `discFixedPointIso_hom_app` states

$$\big(d(x)\big)(m) = (\operatorname{res}_f \otimes \mathrm{id}_{A'})\big(\chi(m)\big)
\qquad (m \in M),$$

where $\operatorname{res}_f : C \to \tilde B_\gamma$ is `coverRestrict … f hf`. The map $f$
need not land in the marked component: $\chi$ is the extension of $c(x)$ to all components
of $Z$ over $b_0$, which exists and is unique because `hc` presents $Z$ over $b_0$ as induced
from $Z_0$.

## The equivariant extension

The definition `discFixedPointLift A b₀ E U b Q hc A' x` is this extension: the inverse of
the isomorphism `inducedPresentationIso … hc` of the induced presentation of $Z_0$, applied
to $c(x)$ (transported along `contragredient_comp`, which identifies the restriction to $L_2$
of the contragredient of the cameral representation with the contragredient of its
restriction). It is a $W \rtimes D$-equivariant character
$M \to (C \otimes A')^\times$, and

* `discFixedPointLift_restrict`: its restriction along $C \to C_0$ is $c(x)$;
* `discFixedPointIso_hom_app_lift`: $\big(d(x)\big)(m) =
  (\operatorname{res}_f \otimes \mathrm{id}_{A'})\big(\mathrm{lift}(x)(m)\big)$ for all
  $m \in M$, which is `discFixedPointIso_hom_app` with $\chi = $ `discFixedPointLift … x`.

## Supporting lemmas

* `FixedWeil.eqToHom_app_apply`: the transport between point functors of equal lattice
  actions keeps the characters.
* `inducedPresentationIso_hom_app_apply`: the isomorphism of an induced presentation
  restricts characters along the presenting map (definitionally, through
  `FixedWeil.inducedIso_hom` and `FixedWeil.restrictCover_app`).
* `eqToHom_inducedPresentationIso_apply`: the same after a transport.
* `isoChain_hom_app`: for isomorphisms of group valued functors $c$, $\Phi$, $\Psi$ and
  equalities $h_1$, $h_2$, the composite
  $c \cdot h_1 \cdot \Phi^{-1} \cdot \Psi \cdot h_2$ sends $x$ to $h_2(\Psi(\chi))$ whenever
  $\Phi(\chi) = h_1(c(x))$.
* `presentationChain_apply`: the formula for any composite of the shape of
  `discFixedPointIso` built from two induced presentations.

## Proof

`discFixedPointIso_hom_app` is `presentationChain_apply` applied to the factors of
`discFixedPointIso`, with the lattice identities `contragredient_comp` and
`contragredient_cameral_inl`. `presentationChain_apply` substitutes the two lattice
equalities, identifies $\chi$ with the inverse image of $c(x)$ under the first induced
presentation (values compared with `Units.ext`), applies `isoChain_hom_app`, and closes by
definitional unfolding of the second presentation. The final application needs a raised
heartbeat limit because it unfolds `discFixedPointIso`.

`discFixedPointLift_restrict` rewrites the restriction as the induced presentation applied to
`discFixedPointLift … x` (`inducedPresentationIso_hom_app_apply`), cancels the inverse with
`Iso.inv_hom_id_app`, and ends with `FixedWeil.eqToHom_app_apply`.
`discFixedPointIso_hom_app_lift` applies `discFixedPointIso_hom_app` to the lift and
`discFixedPointLift_restrict`.

## Origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8.1: on a completed disc, points
of $J^\flat$ are the $W$-equivariant characters on the normalized cameral algebra. The formula
makes the identification explicit, so that a homomorphism into $J^\flat$ can be compared on
the generic fibre of the disc with the cameral Weil restriction.
