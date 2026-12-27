# The ordinary comparison at one finite pair of groupoids

`OrdinaryCountStatement` is an internal reduction of the ordinary fundamental lemma in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.11, using the local mass calculation of Proposition 8.2.5. Its sole input is an `OrdinaryPair` $P$.

Use the endoscopic parameter on the disc and its image under the transfer. `OrdinaryPair.generic_transfer` identifies the generic point of this image by associativity. There exist models $M$ and $N$ for the ambient and endoscopic cameral tori respectively. `KostantOrbit.IsNeutralModel` specifies each one as a smooth relative identity component of the corresponding section centralizer with geometrically connected fibres. The inclusion induces the identity in the prescribed generic coordinates, and `IntegralConjugation` holds over every valued extension.

An isomorphism of the ambient separable closure with the standard one exists. There is one completed parameter $\xi$ characterized by `IsCompletedParameter` for every such isomorphism. There are a matching torus isomorphism $i$, a lift of geometric Frobenius preserving integrality on the completed unramified field, and presentations $A,B$ of the two Lie coset fibres for these models and that Frobenius. Their twisted groupoids are finite and their stable cardinalities have positive real parts.

Let $U=M(\mathcal O_F)$ and $V=i^{-1}(N(\mathcal O_F))$, viewed in the same rational torus, and put $C=U\cap V$. Both indices are positive. For the presentations furnished in the statement, the ordinary comparison is equivalent to

$$[V:C]\,\#_\xi A = |k|^r [U:C]\,\# B.$$

Here $r$ is the intrinsic exponent of $P$. The ambient count uses the inverse character in the given twist coordinates. The endoscopic count is stable. Both counts include automorphism denominators. This criterion leaves the displayed identity to prove. It asserts existence of suitable coordinates, without a comparison for arbitrary choices of the coordinate isomorphism.
