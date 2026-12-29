# The integral lattice and fixed level over the completed unramified field

Let $M$ be an integral model of an affine group over a valued field $F$.
For a valued extension $K/F$, the inverse image in $F$ of the integer ring
of $K$ is the integer ring of $F$. Applying the Lie lattice descent criterion
of `GroupScheme.IntegralModel.LieLatticeDescent` to this intersection gives
`extend_lattice_iff`. A rational Lie point belongs to the original lattice
exactly when its extension belongs to the base changed lattice.

Suppose a coefficient automorphism $\sigma$ of $K/F$ preserves and reflects
membership in the integer ring. `integerAut` restricts it to this ring, using
$\sigma^{-1}$ for the inverse. Transport of an integral Lie vector by this
restriction has generic image given by the semilinear conjugation, by
`lieMap_coefficientConjugateLie`. Applying the same argument to the inverse
gives `onSpace_mem_iff`. On group points `conjugate_integral_iff` applies the
corresponding integral point criterion.

Now take $F$ nonarchimedean local and $K$ the completed maximal unramified
extension. Use the Lang subgroup of `RestrictedFrobenius` for a smooth model
with connected special fibre and a lift of geometric residue Frobenius.
The completed field automorphism preserves and reflects integrality, so the
same holds for its group action. For an affine group locally of finite type,
`CompletedLieDescent` identifies the fixed group elements with the image of
rational extension. As this extension also preserves and reflects integral
membership by valued integral point descent, `fixed_level` identifies the
fixed integral subgroup with the image of the original model's integral
points.
