# Gluing the rank-two Whittaker continuation

The rank-two argument of Kazhdan and Patterson (*Metaplectic forms*,
Corollary II.2.4 and Theorem II.3.1) uses a common archimedean normalization.
When a finite right translate is expressed as a finite sum of flat families,
each section supplies a line factorization on the image of its dense open
parameter domain. The intersection of the parameter domains is dense.
Its image over the right half-plane is dense there because the root coordinate
is a continuous linear surjection.

`exists_kpRankTwoWhittakerContinuation_of_line` sums the factorizations on this
common image. The Whittaker product expansion identifies the weighted sum of
the Eisenstein Whittaker coefficients with the finite expression multiplied by
the coordinate Jacquet product and the scalar from the choice of sections and
measures. After cancelling that product where it is nonzero and inserting the
finite Euler factor, the identity gives agreement with a meromorphic expression
on the dense subset. The half-plane gluing places the transition at a prescribed
positive cutoff. Near the origin the continued expression is the meromorphic
one, so multiplication by \(z/2\) and the normalized line limits give the residue.
