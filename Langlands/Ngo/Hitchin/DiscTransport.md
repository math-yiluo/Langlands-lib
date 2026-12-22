# Transport of a frame in the product construction

In the construction of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), §4.15, p. 84, comparing a twisted object to a glued object
requires an identification on the complement. These categorical lemmas
use the indexed patches and notation of `DiscFrames`.

Let $A$ be the reference object in the groupoid on the complement.
For a patch $P$ and an arrow $g : P_U → A$, `transport` keeps all disc
objects and precomposes each overlap identification by the restriction
of $g^{-1}$. Thus `intoPatchEquiv` splits an arrow into a patch with open
part $A$ into $g$ and compatible arrows from the transported modifications.
The two constructions are inverse by cancellation on the punctures.

For any equivalence from a global category to patches, `glueFrame` uses
the counit to identify the open restriction of a glued object with $A$.
Conversely `recover` uses `assembleIso` and the unit to reconstruct a
global object from its own transported modifications. `intoGlueEquiv`
transfers the arrow formula by full faithfulness and allows any equivalent
indexing of the open identifications.

Finally suppose a global autoequivalence $F$ and an autoequivalence $H$
on the open commute with restriction up to a given natural isomorphism.
If a global object $Y$ restricts to an object isomorphic to $H(A)$,
`exists_translate` exhibits $Y$ up to isomorphism as $F$ applied to a
glued modification. Indeed full faithfulness of $H$ gives an open frame
for $F^{-1}(Y)$, so one can apply `recover` and translate back. This last
claim concerns only objects satisfying the indicated open condition.
