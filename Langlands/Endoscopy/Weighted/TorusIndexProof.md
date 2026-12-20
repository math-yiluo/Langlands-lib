# Reduction of compact torus points by characters

`torusIndex` proves `TorusIndexStatement`. The argument uses the full
compact subgroup \(K\) and its positive subgroup \(P\) on each side.
It compares the two quotients through their images in the same group
of functions \(X\to\bar k^\times\).

## The reduction map

Evaluate each geometric character on a rational point of \(K\) after
extending scalars to the separable closure. These evaluations are
units. Indeed, `reductionHaar` makes \(m=[K:P]\) finite and positive,
so the \(m\)-th power of the point belongs to \(P\). Its character
values reduce to one by `torusPositiveCharacters`. Thus the original
values have valuation one in multiplicative notation.

Reduce the evaluations using the residue identification of the tame
frame. The same character criterion identifies the kernel of this
homomorphism with \(P\) viewed as a subgroup of \(K\).

## Image and comparison

`mem_range_iff` characterizes the image by three conditions on \(f\).

* \(f(x+y)=f(x)f(y)\).
* \(f(gx)=\bar g f(x)\) for every absolute Galois element \(g\),
  with actions given by the lattice chart and the residue frame.
* Some positive \(n\) prime to the residue characteristic kills all
  values of \(f\) under exponentiation.

The first two conditions follow from character evaluation and Galois
equivariance. For the third, \(m\) kills the image. Injectivity of
Frobenius removes its residue characteristic factors.

Conversely, lift the values to \(n\)-th roots of unity in the inertia
fixed field. Uniqueness of lifts preserves multiplication and Galois
equivariance. The geometric torus splits over the separable closure,
so `exists_rationalPoint_characterValue_eq_of_equivariant` gives a
rational point with these character values. Its \(n\)-th power lies
in \(P\). Every rational character valuation is integer valued, so
vanishing on this power implies vanishing on the point. This places
the point in \(K\), and its reduction is \(f\).

`TorusIndex.index_eq_card` expresses the compact index as the cardinality
of any set of functions characterized by these same three conditions.
It uses `Subgroup.index_ker` with the reduction map.

Related Galois elements have equal residue actions by
`TameFrame.realizes_iff` and equal lattice actions by hypothesis.
Existence of partners in both directions makes equivariance equivalent
across the two fields. The image descriptions now coincide. Applying
`Subgroup.index_ker` twice gives the claimed equality of indices.
