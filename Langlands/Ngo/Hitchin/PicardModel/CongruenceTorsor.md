# Comparing reductions whose frames have the same image

`CongruenceLift.determines_of_extends` reduces `MarkedReduction.Determines`
to extending sections of smooth surjective morphisms from the mark to an
fppf cover, with equality along the entire inverse image of the mark.

Suppose two torsors $P,R$ under $G$ map equivariantly to the same torsor
$Q$ under $H$ along $G\to H$. Assume congruence lifting on flat tests.
Then the map $R\to Q$ is injective on points of flat tests. Indeed two
points with the same image differ by a group element mapping to the unit,
and this element is the unit by uniqueness.

Extend the pair of frames on $P$ and $R$ to sections on a common fppf
cover $U$ using smoothness of the product. Their images differ by an
$H$-point equal to the unit along the mark. Lift that difference and
translate the section of $R$ to arrange exact equality of images on $U$.

On $P\times U$ translate the corrected section by the element taking the
chosen section of $P$ to its universal point. The resulting map to $R$
has the required composite to $Q$. The two maps on $P\times U\times U$
have equal composites and hence agree by flat-test injectivity. This
proves descent along the effective epimorphism $P\times U\to P$.
Testing on $G\times P$ gives equivariance by the same injectivity, and an
equivariant map of torsors under a common group is invertible.
