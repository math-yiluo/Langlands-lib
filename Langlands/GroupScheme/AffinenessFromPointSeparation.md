# Affineness from separation of the unit by affine homomorphisms

`AffinenessFromPointSeparationStatement` is an affineness criterion for a
smooth connected group scheme over an algebraically closed field. For each
nonidentity rational point, it assumes a homomorphism to an affine group
whose value at that point is nonidentity. The homomorphism and affine target
may depend on the point.

The argument uses the canonical affinization with its smooth connected
anti-affine kernel. Every homomorphism to an affine group kills that kernel.
The separation hypothesis and monicity of the kernel inclusion therefore
make its unit the only rational point of the kernel. Each closed point of
the kernel is rational. The unit is closed and closed points are dense, so
the unit inclusion is surjective. Smoothness gives a reduced kernel, making
the closed unit inclusion an isomorphism. The canonical affinization is
then finite by descent from its finite kernel, and the source is affine.

This supplies the affineness step in the argument of Brian Conrad's
*A Modern Proof of Chevalley's Theorem on Algebraic Groups*, manuscript
pp. 4–5, once a family of representations separating the unit is known.
The use of the canonical anti-affine kernel gives the implication directly
from pointwise separation.
