# The sign at a ramified real place

`not_norm_neg_one` is the arithmetic step in the proof of injectivity in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, p. 1253. Let $w$ be a complex place of the quadratic field
extension $E/F$ above the real place $v$. Let $a_v$ be the idèle class of
$F$ represented by the idèle with coordinate $-1$ at $v$ and $1$ elsewhere.

The map of idèle classes $C_F\to C_E$ sends $a_v$ to $j(-1)$ because
$w$ is the only place above $v$. On the other hand, the inclusion of
$N_{E/F}(x)$ equals $x\sigma(x)$ by `ideleClassNormGaloisProduct` and
enumeration of the two automorphisms. If $j(-1)=x\sigma(x)$, injectivity
in `ideleClassGaloisDescent` would make $a_v$ a norm.

The Artin kernel theorem `arithmeticFiniteArtin_ker_ideleClassNorm` would
then give trivial Artin symbol. To compute the symbol, `compare_single`
identifies the two realizations of the single-place class by comparing all
infinite coordinates and the finite part. The local and global
compatibility `arithmeticGlobalNormResidueMonoidHom_comp_infinitePlaceIdeleClass`
identifies the arithmetic symbol of $a_v$ with the inverse of the chosen
local symbol at $v$ evaluated at $-1$. Because $v$ ramifies in $E$,
`chosenInfinitePlaceArtinMonoidHom_neg_one_ne_one_of_ramified` shows that
this local symbol is nontrivial on $-1$, a contradiction.

X.9 argues instead with the product formula for the quadratic character
$\kappa$ of $E/F$. In the Lean proof that formula is contained in the
kernel theorem: the Artin map on idèle classes is trivial on principal
idèles.
