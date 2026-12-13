# The Gauss phase and the complex open cell

The rank-two comparison with the Whittaker integral in Kazhdan and Patterson,
*Metaplectic forms*, §II.3, uses a negative additive character on the simple root.
The following coordinate identities allow the complex open-cell formula to be used
for the actual adelic character and for any nonzero multiplier.

For a complex place $p$ of a totally complex field, write $e_p$ for the equivalence
from the completion to $\mathbb C$. The character `gaussPhaseCharacter` takes $z$ to
$\psi_p(-e_p^{-1}(az))$ for $a\in\mathbb C^\times$. Adelic duality, through
`globalInfiniteAdditiveComponent`, gives nontriviality of the restriction since the
original character is nontrivial and trivial on the diagonal. The displayed change
of variable is continuous and surjective. Identifying the single-place inclusions
and applying `exists_complexScaledCharacter` gives `exists_gaussAdelicComplexPhase_eq`.
The resulting scale incorporates both the negative sign and the factor $a$.

`gaussJacquetIntegral_eq_openCellIntegral` treats any scaled standard character.
There is a single strictly upper entry. The upper-entry homeomorphism pulls the
unipotent Haar measure back to a one-factor product, and evaluation at the unique
index preserves the supplied scalar Haar measure. In these coordinates the unipotent
is the transvection with that entry. The long Weyl element is the reversal matrix,
and the Whittaker character reads exactly that entry. The two integrands at the
identity agree after commuting their complex factors. No extra volume factor occurs.
