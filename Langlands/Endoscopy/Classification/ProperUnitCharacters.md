# Testing a Weil quotient by characters

This is an alternative criterion for the unit coordinates of `ProperUnitQuotient`, used to express the character twists of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.6 and 1.10. The criterion uses rank-one reciprocity and separation by characters of finite quotients.

For a group homomorphism $a:V\to G$ from a topological group, `CharacterTests` requires two properties.

* The characters of $G$ with continuous pullback along $a$ detect the identity of $G$.
* Every continuous complex character of $V$ with finite image factors through $a$.

No topology is required on $G$. `CharacterTests.pull` proves that both properties persist on precomposing with an isomorphism of topological groups. The second property uses the inverse isomorphism to transport a character to the original domain.

For a local Weil group, `CharacterTests.kernel` proves equality of the kernel of reciprocity and that of $a$. In one direction, each continuous pullback comes from a character of the field units by `RankOne.weilCharacter_fieldCharacter`. It therefore kills the kernel of reciprocity, so detection on $G$ gives the inclusion. In the reverse direction, if a Weil element has nontrivial reciprocity value, `exists_open_finiteIndex_excluding` gives an open finite-index subgroup of the multiplicative group excluding the value. The quotient is discrete and finite. `CharacterSeparation.exists_discrete_character` detects the class of the value there. Its pullback to the Weil group has finite image and hence descends through $a$, so the element lies outside the kernel of $a$. `intermediate_kernel` carries this result to common closure coordinates via `standaloneWeilEquiv` and the induced reciprocity candidate.

For a map to catalogue units whose permitted characters have continuous pullback, `existsUnique_iff_characters` shows that a unique realizing unit chart exists exactly when the map is surjective and passes the two tests. Sufficiency uses the kernel calculation. Conversely, the chart transports the separating characters of field units to catalogue units, and rank-one reciprocity in fact gives descent of every continuous Weil character.
