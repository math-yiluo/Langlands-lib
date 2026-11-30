# The block model and the ambient preimage of the Levi

Fix a central cocycle \(\sigma\) of the ambient general linear group,
the untwisted cocycles \(\kappa_i\) of the blocks, a bimultiplicative
symbol \(H\) and an integer \(c\). The comparison has three
hypotheses:

- \(H\) is skew-symmetric, \(H(b,a)=H(a,b)^{-1}\);
- the restriction of \(\sigma\) to each embedded block is the
  determinant-twisted cocycle \(\kappa_i\cdot H(\det,\det)^{c}\);
- for \(g\) and \(h\) in two distinct embedded blocks, the ratio
  \(\sigma(g,h)/\sigma(h,g)\) is \(H(\det g,\det h)^{2c+1}\).

The last two are the evaluations of `blockLeviCocycle` in the same-block
case and, using skew-symmetry of \(H\), of its commutator ratio in the
distinct-block case. Skew-symmetry is needed: without it the block model
can be nonabelian over two blocks of size one while the ambient Levi
preimage is abelian.

Pull back the ambient cocycle along the block diagonal embedding. The
ratio splitting for a finite product gives a cochain from the block
cocycle to this pulled-back ambient cocycle. With the block embedding
on the base, it gives `leviCoverMapData` and the resulting map on
extensions. The base embedding is injective and the cochain acts on
each fiber by multiplication by a unit. Consequently the image is the
full Levi preimage. `leviCoverEquiv` fixes the central coefficients and
respects the distinguished lifts from each individual block.

Banks, Levy, and Sepanski, *Block-compatible metaplectic cocycles*, §3,
Theorem 11, printed pp. 156–158 (PDF pp. 26–28), give a block formula for
their particular normalized section. This module gives the extension
comparison from the two stated restriction laws and skew-symmetry of
\(H\). The equality of the
ambient and block cocycles for that choice of section needs the
section calculation of the source.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
