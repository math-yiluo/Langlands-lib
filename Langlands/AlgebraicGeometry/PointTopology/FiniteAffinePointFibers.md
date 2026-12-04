# Lifting and separating complex points of finite affine maps

Let \(A \to B\) be a map of complex algebras, compatible with the complex
structures. Complex points are complex algebra maps to \(\mathbf C\), and
`precomp` restricts a point of \(B\) to a point of \(A\).

`surjective_precomp_of_injective_integral` proves that restriction is
surjective when \(A \to B\) is injective and integral and \(B\) is of finite
type over \(\mathbf C\). The proof lifts the kernel of a point of \(A\) to a
maximal ideal of \(B\) by lying over. Zariski's lemma and algebraic
closedness identify its residue field with \(\mathbf C\). The resulting
point of \(B\) restricts to the original point, since complex points of
\(A\) with the same kernel coincide.

`finite_precomp_fiber_of_moduleFinite` proves that, when \(B\) is a
finite \(A\)-module, the points of \(B\) over a given point of \(A\) form a
finite set. They are \(A\)-algebra maps \(B \to \mathbf C\), which are
finite in number by the field-valued point bound for module-finite
algebras.

`exists_separating_element_in_fiber` gives, for a point \(y\) of a finite
\(A\)-algebra \(B\), an element \(b\) such that every point \(z\) in the fiber
of \(y\) with \(z(b) = y(b)\) equals \(y\). For each other point \(z\) in the
fiber, choose an element whose values at \(y\) and \(z\) differ, and
subtract its value at \(z\). The product of these elements vanishes at all
the other points and is nonzero at \(y\).
