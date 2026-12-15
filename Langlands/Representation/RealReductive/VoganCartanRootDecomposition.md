# Root decomposition in complex Cartan coordinates

For a `VoganCartan` the weights are complex-linear forms on the complex span of the Cartan in the ambient Lie algebra. `VoganCartan.restrictWeight` restricts these forms to complex-valued real-linear forms on the real Cartan. This internal change of coordinates gives access to the root decomposition for real Cartans.

Restriction is bijective. The real Cartan vectors span the complex Cartan, which gives injectivity by induction on the span. For surjectivity extend a form to the full real Lie algebra, extend scalars, and restrict to the complex Cartan. The same span induction on the bracket equation identifies the two versions of each root space. Consequently the root predicates agree, and the joint weight spaces including weight zero span the full complex Lie algebra.

The zero space of the adjoint weights equals the complex Cartan by commutativity and the real and imaginary parts of a zero-weight vector. The one-dimensionality of each nonzero root space and the purely imaginary and real values of roots on the compact and split parts, respectively, follow by restriction from the corresponding Cartan root theorems.
