# Maps of affine similitude schemes

Let \(f \colon A \to B\) be a homomorphism of algebras over a commutative ring \(R\). Suppose the anti-involutions of \(A\) and \(B\) commute with \(f\). Then \(1\otimes f\) carries the involution of \(S\otimes_R A\) to that of \(S\otimes_R B\) for any commutative coefficient algebra \(S\). It takes a similitude \((g,\mu)\) to \(((1\otimes f)(g),\mu)\) and preserves multiplication.

The tensor maps \(1\otimes f\) commute with scalar extension along \(S\to S'\). Thus the homomorphisms on similitudes give a natural transformation. For finite bases of \(A\) and \(B\), `Langlands.Shimura.AlgebraInvolution.SchemeModel.mapHom` is the corresponding morphism of affine group schemes, constructed by `GroupScheme.Corepresented.groupSchemeMap`. Its point formulas describe the resulting map on arbitrary and affine test schemes.

An algebra equivalence has an equivariant inverse. The two induced maps compose to the identity on the first tensor coordinate and on the multiplier. By `GroupScheme.hom_ext_points` they are inverse scheme morphisms, giving `Langlands.Shimura.AlgebraInvolution.SchemeModel.congrIso` for arbitrary choices of bases.
