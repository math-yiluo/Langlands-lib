# Characters of local twisted triplets

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.5, p. 8 and I.1.13, pp. 23–24, associate to a class
$\mathbf a\in H^1(W_F,Z(\widehat G))$ a continuous character of $G(F)$.
Here the character is constructed by functorial extension from tori. The
normalization is explicit in terms of the [local torus laws](../TorusLLC/Laws.md).

For a torus law $L$, `TorusLaw.characters` selects its unique natural extension
by `characterExtension_spec`. `TorusLaw.pinned` uses `pinnedParameters_spec`
to express this family as a homomorphism on the central Weil classes of the
chosen pinning. `T.character L` evaluates that homomorphism at the class of
$T$. The action of the twisted space plays no role in this evaluation. In
particular the construction imposes no triviality condition on the fixed
center.

The following specializations require only the triplet.

| Definition | Torus law | Opposite law |
| --- | --- | --- |
| `nonarchCharacter` | `geometricTorusLaw F` | `arithmeticTorusLaw F` |
| `realCharacter` | `realTorusLaw` | `oppositeRealTorusLaw` |
| `complexCharacter` | `complexTorusLaw` | `oppositeComplexTorusLaw` |

The first column of laws uses geometric reciprocity at a finite place,
real reciprocity as in `TorusLLC.Real` and identity reciprocity over the
complex numbers. Each opposite law reverses reciprocity.

`LocalCharactersStatement` asserts `TorusLaw.OppositeCharacters` for each
row. Both laws have the natural extension and pinned evaluation properties
of `RealizesLocal`. The resulting character is continuous and agrees with
any realization of the same law in pinned coordinates. Switching columns
inverts this character for the same class. The statement concerns the
character map and its normalization. It does not assert that the map from
central classes is injective or surjective.
