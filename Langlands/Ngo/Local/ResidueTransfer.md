# Rational endoscopic kernels

In Ngô §3.11, pp. 54–55, a closed point with residue field $K$ over
$k$ contributes a group over $k$. Over an algebraic closure it splits
into a product indexed by the embeddings of $K$. Its dimension is the
residue degree times the order of the endoscopic divisor.

`HasResidueKernel k m r` records this conclusion for a homomorphism
of smooth affine commutative groups over $K[[t]]$, where $K/k$ is
finite separable. It includes the Picard sequence over $K$ in the sense
of `HasPicardSequence`, Lie colength $r$, and a smooth kernel model.
For each $k$-algebra $A$, the points of its Weil restriction inject into
the source Picard group on $K\otimes_k A$ with image the kernel. The
restricted group has dimension $[K:k]r$. Its geometric factors are
the groups of the kernel models on the extended discs.

`hasResidueKernel_of_extension` deduces this predicate from generic
invertibility and the Lie colength after one coefficient field extension.
It descends generic invertibility by faithful flatness, uses invariance
of Lie colength, and constructs a smooth model over $K$. The dimension
and product formulas then follow by Weil restriction.

`hasResidueKernel_of_endoscopicTransfer` applies this argument to a
specified form of a split endoscopic transfer. Its inputs include
`EndoscopicPicardStatement`, an identification of the extended
homomorphism with that transfer and a local equation whose image is
associated to the split resultant. The ambient discriminant must be
nonzero on the generic point. `order_eq_of_extension` compares the
orders by injectivity on coefficients and the order-zero property of
units. The resulting dimension uses the original local equation.
