# Cancellation of the adjustments at a matched reference pair

The proof of Proposition 4.4.1 of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), §4.4, reduces the pairing contribution at a rational reference pair to evaluation against a single global dual point. Here the same lift $s_{\rm sc}$ is used at every place. Fix a refined family and a torus match to its endoscopic torus.

`matchedPoint` transports the refinement to the matched torus at a place $v$. Write $z$ for the first coordinate of the image of an adjoint cocharacter $x$ under `TorusMatch.coordinates`. The second coordinate is zero by `coordinates_project`. Thus `matchedPoint_coordinates` computes the pullback on $x$ as
$$
(s_{\rm sc}\,\dot y'_v)(z).
$$
The same projection lemma identifies the classes of $x$ and $z$ in the adjoint fundamental group. Hence `scRestriction_factor_coordinates` evaluates the central correction on $x$ as $\dot y'_v(z)$. Dividing proves `correctedPoint_eq`. The resulting `commonCharacter` sends $x$ to $s_{\rm sc}(z)$ and involves no local choices.

Take a reference lift for a family of rigid twists with canonical local extensions. The pairing contribution is the correction pairing times the inverse of the torus pairing of the projected class with the matched point. `matchedPairing_congr` applies `pairingTerm_congr` to the equality of the corrected characters for any two adjustments and factorizations at the same place. If the decomposition groups cover the finite quotients and a global torus family respects localization, `matchedPairing_product` applies `pairingTerm_product` with the common character. This gives finite multiplicative support and product one for the pairing contributions. The quasi-split factors and the extension from the reference pair to adelic pairs are separate from this calculation.
