# Endoscopic Picard groups on a twisted disc

`TwistedEndoscopicPicardStatement` formulates the exact sequence (3.11.1)
and the dimension formula of Lemma 3.11.2 in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.11, pp. 54–55, for smooth affine commutative
models of the two twisted cameral root functors. The comparison is the given
transfer compatible with the root functors in common frames. Both root data
satisfy the good characteristic hypothesis. The image of the endoscopic
parameter must lie in the regular semisimple open on the punctured disc.

Let the residue field $K$ be finite separable over $k$ and let $L$ be an
algebraically closed extension of $K$. The common torsor has a frame on
$L[[t]]$. For **every** such frame and choice of complementary half of the
roots, the pulled back resultant is nonzero. Write $r$ for its order.
The statement uses the equation of §1.10.3 in this frame to measure the
multiplicity, so it requires no choice of global equation on the twisted base.

`HasResidueKernel` gives the following conclusions for the original transfer.

* Over $K$ the transfer is an isomorphism on the punctured disc. Its local
  Picard map has affine kernel of dimension $r$. The inclusion identifies
  this kernel on every affine test. The map is faithfully flat locally
  surjective on sections, and kernel sections locally come from the boundary.
  Over algebraically closed fields surjectivity holds directly, and the
  identification with the quotient of positive loops respects the boundary.
* The Lie map has colength $r$.
* After Weil restriction to $k$, the kernel on affine tests has dimension
  $[K:k]r$. Its base change to any algebraically closed extension of $k$
  is isomorphic to the product of the geometric kernels indexed by embeddings
  of $K$ into that field.

The colength and the affine test formulation express the comparison via
smooth integral models and permit descent of the dimension calculation.
