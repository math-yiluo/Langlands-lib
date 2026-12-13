# Primitive elements and the cotangent space of the Cartier dual

Let \(A\) be a finite-dimensional commutative and cocommutative
bialgebra over a field \(k\). The counit of its convolution dual
evaluates a functional at \(1\in A\). Write \(I\) for the kernel of
this counit. `DieudonneCovectors.primitiveDualCotangentEquiv` identifies
the ordinary primitive elements of \(A\) with the linear dual of \(I/I^2\).
The functional associated to \(a\in A\) sends the class of \(\xi\in I\)
to \(\xi(a)\). The primitive coproduct identity makes this evaluation
zero on products of two elements of \(I\).

For the inverse, pull a functional on \(I/I^2\) back to \(I\) and extend
it to the convolution dual by the projection \(\xi\mapsto \xi-\xi(1)\epsilon\),
where \(\epsilon\) is the original counit. Finite-dimensional biduality
represents the extension by an element of \(A\). The extension vanishes on
the original counit and on \(I^2\), which is the annihilator criterion for
an element to be primitive.

For a finite commutative group scheme this is the identification of
maps to the additive group with the tangent space of its Cartier dual
in Jean-Marc Fontaine, *Groupes p-divisibles sur les corps locaux*,
Astérisque 47–48 (1977), Chapter III, Proposition 3.2, p. 139. Together
with the one-entry covector identification it computes the kernel of
Verschiebung.
