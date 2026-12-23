# From the infinite orbit to the ordinary geometric term

`HasArchFactor F a` means that `F` on the determinant norm-one group is
the product of `a` on the tuple at infinity and a function of the finite
coordinates. `hasArchFactor_joint` verifies this for `kpJointLinearTest`,
using the finite-place product for the second function.

The lemma `HasArchFactor.term_zero` applies the adelic comparison
`kpJointOrbitProducts.integral_eq` to a regular semisimple rational matrix.
Select the embedding of all infinite places, and compare with the zero
function on the same orbit. Conjugation preserves determinant norm one,
so the factorization applies on the orbit. The complementary projection
preserves every finite coordinate by `kpJointAdelicSplit_snd`. The equality
of the infinite integrals now follows from `VanishesOnArchOrbit`, for the
local measures furnished by the comparison. Multiplication by the
centralizer covolume preserves zero.

`HasArchFactor.ordinaryRegularTerm_zero` applies this calculation to
the representative chosen in `ordinaryRegularTerm`. For classes in
`ellipticSingularRoots` the hypothesis need only be checked at trace zero,
by `trace_eq_zero_of_mem_ellipticSingularRoots` and the primitive root
hypothesis. This gives `HasArchFactor.ellipticTerm_zero`.
