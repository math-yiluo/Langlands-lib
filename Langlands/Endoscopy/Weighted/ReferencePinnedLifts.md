# Pinned lifts for the absolute words

The normalizer calculation for the absolute product of Mœglin–Waldspurger I.6.3 (13) uses both geometric and complex groups. `AbsoluteWord.TitsAction.geometric` and `dual` construct `Lifts` from the Library's respective pinned products. In both cases the action on the datum is given by a group homomorphism with a specified lift of its Weyl subgroup. `ReferenceTitsAction` then proves the full section law and inversion length for the pulled-back word.

## Geometric points

Let \(p\) be a split pinning. The representatives are evaluated using `canonicalTitsProduct`, then mapped by a homomorphism out of the rational points over the splitting field. The labels come from the coroots evaluated at \(-1\). The action must carry the pinned simple representatives and these coroot signs to those indexed by the based projection.

The proof specializes the canonical section formula to two copies of one simple reflection. The empty and one-letter expressions evaluate to the identity and the corresponding pinned lift. A simple reflection makes only its own positive simple root negative, so the finite product in the defect is the single coroot sign. This proves `simple_square`. The conjugation action of the representative on the torus gives `simple_label` by `Splitting.corootValue_map`. The opposite coroot inverts the value, which is unchanged at \(-1\). All the identities survive the given homomorphism.

## Dual matrices

The dual construction uses `DualTits.SimpleLifts` and the simple root homomorphisms in a matrix realization. The label of an index \(i\) is the tensor point of the **root** \(\alpha_i\) at \(-1\), since this is the coroot on the dual side. The reduced product and square follow from `DualTits.tits_eq` and `DualTits.simpleTits_sq`. Conjugation of the torus by a simple lift transports the tensor point by the corresponding reflection.

The matrix action is required to be realized for each acting element by conjugation by a matrix in a pair of the given subgroup. It must act on the dual torus by the based projection and permute the positive simple root homomorphisms accordingly. The theorem `DualTits.simpleTits_conj_aut` then gives the action on the simple lifts. The tensor-point identity `aut_sign` proves the action on all labels by the compatibility of the weight and coweight maps. These hypotheses concern the pinning and action. No inversion-length or section-law hypothesis on the full action is used.
