# The connected coefficient under a simple wall shift

`wallLeviConnectedPositiveRoots` transfers the positive roots orthogonal
to the distinguished wall to the Cartan of the connected zero Levi. It
uses `wallLeviPositiveRoots` and the Cartan equivalence for the identity
component.

The main result `exists_limit_connectedWallCoefficientBlock` starts with a
connected ambient group, a compact inverse Cayley Cartan and the attached
split part. The inverse Cayley root is simple in the indicated system.
The parameter $\lambda$ is dominant, pairs to zero with this root, and
$\lambda-\rho$ is analytically integral. Write $\mu$ for the simple wall
shift. Given an ambient Hilbert bottom factor of weight $-\mu$ and a
connected zero Levi discrete series of the transported parameter
$\lambda+\mu$, the connected coefficient block has a Hilbert model which
is a limit of discrete series at the transported $\lambda$ for this
positive system. This conclusion allows a singular parameter. It does
not assert that the model is nonzero or unitary.

The proof uses the following consequences of Cartan transport and
translation.

1. `compactCartanWeightSpace_restrictComponent` identifies the weight
   spaces by the Lie equivalence. The compact central character pulls
   back along the induced map on centers by
   `representsCartanCharacter_identityComponent`. Thus a character
   equality on the component implies the corresponding equality on the
   original group. The isolated bottom line condition passes to the
   component.
2. `IsIsolatedBottomLine.exists_limit` replaces the translating factor by
   the irreducible Hilbert factor of `TranslationIsolatedLine`. For a
   discrete series with the shifted parameter, the central character is
   computed in the common chamber. The admissible Hilbert realization
   of the translation is a limit by
   `isLimitOfDiscreteSeries_iff_downwardTranslation`.
3. The root lift condition of `ParabolicSplitIsolatedLine` holds because
   each positive root of the wall Levi comes from a positive root
   annihilating the wall normal. The inverse Cayley transport is injective
   by `inverseCayleyForm_splitWallParameter`. The matched shift has both
   split parts zero, so the isolated line theorem applies to the zero
   split weight. Dominance and analytic integrality of the shift descend
   by `CayleyLeviParameter` and the identity component equivalence.
   Applying the preceding two steps gives the claimed limit for the
   whole connected coefficient block.
