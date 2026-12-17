# A smooth cameral parameter with a regular marked lift

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Lemmas
5.4.8 and 5.6.4, printed pp. 97 and 101, uses a smooth cameral parameter
in the degree range \(\deg D > 2g(X)\). This statement isolates the
intersection with the pointed scheme of §5.3.1. The field is algebraically
closed. The hypothesis about `V` is the input from §4.7, a nonempty open
of the representing scheme on whose rational parameters the cameral curve
is smooth. Existence of `V` is a separate question about the toral map.

`PointedSmoothLocusStatement` asks for a rational point `z` of any dense
open `U` of the pointed scheme. The parameter obtained by pulling back the
pointed characteristic must classify to the image of `z` in `V`. At the
fixed mark the characteristic must be regular semisimple and its specified
toral lift must lie over that mark and project to precisely that value.
The conclusion includes smoothness of the cameral curve. Keeping membership
in `V` allows the same point to inherit further properties of its parameters,
such as irreducibility of the split curve on the transverse locus.

The intersection argument uses evaluation at the fixed mark as in §4.7.2.
The positive weighted presentation of the characteristic bundle and the
degree bound give smooth surjective evaluation with geometrically
irreducible fibres over an affine space. Thus the base is irreducible and
the nonempty open of regular values at the mark meets `V`. Surjectivity of
the toral map supplies lifts. The resulting nonempty open of the pointed
scheme meets `U`, and local finite type over the algebraically closed field
gives a rational point. For Lemma 5.6.4 one takes `U` to be the dense open
greatest stratum from §5.3.3. On a smooth cameral curve normalization has
zero defect, so constancy on this stratum is the relevant comparison.
