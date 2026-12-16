# Freeness by elimination over the exterior algebra

`Langlands.Algebra.exteriorFreeness` proves `ExteriorFreenessStatement` by
combining `exteriorSummand` and `exteriorSubquotient`. The proof works with
left modules over \(A=\bigwedge_F V\) throughout. It uses the exterior basis
in place of the duality argument at the end of Ngô §7.7.

## Finding a unit coordinate

Fix an ordered basis of \(V\) and let \(z\) be the product of all basis
vectors in order. For a subset \(s\) of the basis indices, a signed product
of the complementary vectors picks out the coefficient of \(s\) in every
algebra element whose terms all have degree at least \(|s|\). Indeed,
multiplication on the left by that product kills every monomial meeting
the complement. The only surviving index set can be \(s\), and the sign
makes its product exactly \(z\).

Thus every nonzero \(x\in A\) has a left multiple equal to \(z\), by taking
a term of least degree and dividing by its coefficient. If \(za\ne0\),
right multiplication by \(a\) therefore has zero kernel. It is surjective
by finite dimensionality, and injectivity gives the other inverse identity.
So \(a\) is a unit.

Let \(M\) be finite free. Whenever \(zv\ne0\), some basis coordinate of
\(v\) is a unit. Multiplying that coordinate functional on the right by
the inverse gives an \(A\)-linear map \(l:M\to A\) with \(l(v)=1\).
The kernel is free on the remaining coordinates.

## Direct summands

For a split surjection \(g:M\to N\) with section \(r\), use induction on
\(\dim_F M\). An injective \(g\) is an isomorphism. Otherwise take a
nonzero \(x\) in its kernel. Choose a term of least degree among all basis
coordinates of \(x\). The complementary product above gives
\(0\ne ax=zy\) for some \(y\in M\), since it reduces every coordinate to a
scalar multiple of \(z\). Now \(v=y-r(g(y))\) is in the kernel with
\(zv=zy\ne0\). Normalize a coordinate of \(v\) as above. Restricting
\(g\) to the smaller free module \(\ker l\) preserves a section by composing
\(r\) with \(m\mapsto m-l(m)v\). This proves the claim by induction.
Projection to a direct summand is such a split surjection.

## The middle subquotient

First, an injective map \(f:A^n\to M\) into a finite free module has free
cokernel. For \(n=0\) this is immediate. Otherwise write the source as
\(A\oplus A^{n-1}\), and set \(v=f(1,0)\). Injectivity gives \(zv\ne0\).
After normalizing a coordinate, the induced map
\(t\mapsto f(-l(f(0,t)),t)\) into \(\ker l\) is injective. The original
cokernel map stays surjective on \(\ker l\) since one can subtract
\(l(m)v\) from any representative. Its kernel there is exactly the image
of the induced map, as \(l(f(c,t))=c+l(f(0,t))\). Induction on \(n\)
now proves the assertion.

Finally, for \(K\le H\le M\), freeness of \(M/H\) gives a section of the
quotient map. Subtracting the section composed with the quotient map gives
a retraction onto \(H\), so \(H\) is free. Applying the cokernel argument
to the inclusion of the finite free module \(K\) into \(H\) gives the
required freeness of \(H/K\).
