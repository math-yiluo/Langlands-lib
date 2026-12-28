# Integral families in a single Springer truncation

`SpringerIntegralTruncationStatement` relates the projective truncations
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 3.4.1,
p. 43, to the dimensions in Proposition 3.7.1, pp. 46–47. It is a derived
statement. The field and characteristic conventions are those of §1.1,
p. 8, and the opening of §3, p. 38.

Let $K$ be an algebraic closure of a finite field $k$. Take a split
pinning satisfying `GoodCharacteristic`, a Springer comparison and a
disc parameter regular semisimple on the punctured disc. Fix a finite
type presentation of the local Picard functor and a projective presentation
$M$ of the affine Springer fibre $F$. Let $l$ lift the free component
quotient as in `IsComponentLift`, with $\Lambda$ finitely generated,
abelian and torsion free.

There is a stage $d$ such that for every $n\ge d$ the following hold.

* For any integral domain $A$ over $K$ and any $x\in F(A)$, one element
  of $\Lambda$ translates the entire family $x$ into the image of
  $M_n(A)$. The element may depend on the family. The bound $d$ is
  independent of both the domain and the family.
* The Krull dimension of $M_n$ equals `M.dim`, the supremum of all
  stage dimensions.
* In `complementDimension` for the regular inclusion, the same supremum
  is obtained by restricting to families in the image of $M_n$. These
  are monic integral affine families that miss the regular locus after
  every base change to a nonzero algebra.

Every scheme reduction of $M$ has dimension `M.dim`. This equality also
holds for the target of any surjective étale map from that reduction,
in particular for a scheme quotient with this property.
The comparison leaves the strict inequality of Proposition 3.7.1 open.
