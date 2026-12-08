# Transport of Levi-normalized Jacquet truncations

The Levi unipotent action on a rectangle is `(u,v)·X = u X v⁻¹`.
Under `X ↦ A X B⁻¹`, the action is transported by the group isomorphism
`(u,v) ↦ (A u A⁻¹, B v B⁻¹)`. In the character-change coordinates both
conjugators are diagonal. The scalar in the raised diagonal block cancels
from its conjugation on the unipotent group. The resulting isomorphism and
its inverse are continuous.

Pulling back the normalizing compact open subgroup along this isomorphism
and the additive threshold along the rectangular map makes every admissible
truncation map to an admissible truncation. This proves transport of the
stabilized value with the pushed-forward measure.

`hasCommonAdmissibleTruncations_leviUnipotent` applies compact containment in
the two unipotent factors and the additive orbit construction to this action.
It supplies common admissible truncations in either order of the two ranks.
