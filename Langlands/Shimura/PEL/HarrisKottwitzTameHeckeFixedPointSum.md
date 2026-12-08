# The multiplicity of the normal refinement of a tame Hecke correspondence

Let \(W\) be the tame Hecke intersection for a transporter at level \(U\), and let \(V\) be the chosen normal refinement. `cmIntegralTameHeckeRefinementCoefficient` pulls a coefficient map on \(W\) back to \(V\). The composition identities for maps of integral models identify the pulled-back legs with the forgetting and transporter maps at \(V\).

`cmIntegralTameHeckeFixedPointSum_refinement` applies `placeModelFixedPointSum_torsor_refinement` to the finite geometric torsor from the model at \(V\) to the model at \(W\). For a finite refined fixed-point set, the resulting factor is the deck-group order. `cmSmallTameHeckeRefinement_card` identifies this order with \([W:V]\) for the corresponding full levels in the ordinary Hecke convention.
