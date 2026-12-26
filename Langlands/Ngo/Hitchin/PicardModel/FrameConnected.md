# Connectedness of the affine space of sections

`FrameWeil.affine_connected` proves that the affine Weil restriction of a
smooth affine scheme with geometrically connected fibres along a finite
scheme over an algebraically closed field is connected. This is a geometric
application of `FrameWeil.constant_of_fibreFamilies`.

For a finite algebra \(D\) over the field \(k\) and an affine coordinate
algebra \(B\) over \(D\), the entire fibre \(\operatorname{Spec}(k\otimes_D B)\)
at each point of the mark serves as a connected parameter space joining
the restrictions of the two sections. Take the function on sections to
be the connected component of the associated rational point of the Weil
restriction. The representing equivalence `WeilRestrictionFiniteType.homEquiv`
followed by \(D\otimes_k k\simeq D\) identifies specialization of sections
with composition of algebra maps. Thus this function is constant in
connected families by continuity on spectra.

The algebraic constancy theorem puts all rational points in a single
component. Every prime specializes to a maximal ideal, which is the kernel
of a rational point by finite type and algebraic closedness. Components
are closed, so all primes belong to that same component. Surjectivity of
the affine restriction supplies nonemptiness.
