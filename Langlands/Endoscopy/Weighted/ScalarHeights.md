# Comparing Iwasawa heights under scalar extension

For fields $F\subseteq K$, let $i:M\to G$ and $j:M'\to G'$ be two Levi
embeddings. `LeviExtension i j` consists of identifications $G_K\simeq G'$
and $M_K\simeq M'$ carrying $i_K$ to $j$. The map `point` extends a
rational point and applies the ambient identification. The map `character`
extends a rational character and pulls it back by the inverse Levi
identification.

These constructions give a comparison of the `LocalVertices` definitions
using the parabolic correspondence of `ScalarParabolics`.

## Pairing the charts

Over valued fields, give the two pairs integral models of the ambient groups
and complete lists of local parabolic charts. The map `images` identifies
the lower indices with parabolic images with Levi $i$. The map `upperImages`
identifies the upper indices with images with Levi $i_K$ by composing the
parabolic inclusion with the inverse ambient identification and reparametrizing
the Levi. Distinctness gives injectivity and completeness gives surjectivity.

Assume $G,G',M$ connected reductive and $M,M'$ of equal rational character
rank. Any lower chart exhibits $i$ as a composite of closed embeddings.
Composing the two index identifications with `ScalarParabolics.parabolicEquiv`
gives `chartEquiv`. The lemma `matches_chartEquiv` says that in each resulting
pair the upper parabolic image in $G_K$ equals the extension of the lower one.
This equality is the predicate `Matches`.

## Comparing a matched pair

For nonarchimedean local fields assume the ambient structure maps are affine,
$\operatorname{ord}_K(x)=\operatorname{ord}_F(x)$ on $F$, and `point` sends
integral points into integral points. For any matched charts $C,D$,
`Matches.height` proves

$$
 H_D(\operatorname{point}(g))(\operatorname{character}(\chi)) = H_C(g)(\chi).
$$

The proof uses the equality of subgroup images to factor each inclusion through
the other. Cancelling monomorphisms gives the composition and Levi identities
in `Matches.factors`. The two characters of the upper parabolic obtained from
the Levi retractions agree on the Levi, hence everywhere by
`hom_eq_to_splitTorus_of_levi` applied with the upper unipotent radical.
This is `retract_character`.

Choose a lower Iwasawa factor by the covering property. Its extension, transported
to the upper parabolic, is an upper factor because the integral remainder stays
integral. Apply `LocalParabolic.height_eq` in both fields and pull the characters
back along the retractions. The resulting equality follows from
`valuationHeight_extend`, which uses `rationalCharacterEval_extend` and the
hypothesis on orders in the formula `rationalCharacterValuation_ord`.
