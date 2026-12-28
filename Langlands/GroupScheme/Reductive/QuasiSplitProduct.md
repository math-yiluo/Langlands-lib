# Geometric Borel subgroups in a direct product

Let \(G,H\) be connected reductive groups over a field \(k\) and let
\(B\to G\), \(C\to H\) be geometric Borel inclusions. Their product is
a geometric Borel inclusion into \(G\times H\). Thus `IsQuasiSplit.tensor`
gives quasi-splitness of a direct product. This construction is useful,
for example, for the two products occurring in semisimple descent for
\(SL_2\times SL_2\). It follows from maximality of the two Borels and
the geometry of images of smooth connected groups.

Over an algebraically closed field, `IsBorelSubgroup.factorSolvable`
works for an affine target locally of finite type. Suppose a morphism
\(p:A\to G\) from a smooth connected solvable affine group admits
\(a:B\to A\) with \(pa\) the given Borel inclusion. Factor \(p\)
through its smooth connected closed image using `HomImage.exists_image`.
The surjection to the image is surjective on rational points, so the
image is solvable. Maximality of \(B\) identifies \(B\) with this image
and yields the required morphism \(A\to B\) over \(G\).

The product inclusion is closed. The product of the sources is smooth
and geometrically integral by product geometry for smooth connected
affine groups. Its rational points embed in the direct product of the
two solvable groups of points. To prove maximality, take a smooth
connected solvable closed subgroup containing the product. Each of its
projections admits the corresponding Borel inclusion as a composite,
using the identity section in the other factor. Pair the two resulting
factorizations. Cancellation against the closed inclusions proves the
pair is inverse to the given containment map.

For an arbitrary field the product inclusion over the algebraic closure
is identified with the product of the two base changes by checking
both projections. Transport the preceding result across the source and
target isomorphisms. Closedness and the geometric Borel descent
criterion then give the assertion over \(k\).
