# Fourier support after descent of a conjugation average

Let \(F\) be a nonarchimedean local field, \(A\) a finite-dimensional
\(F\)-algebra with its Hausdorff module topology and continuous ring
operations, and \(B\) a closed \(F\)-subalgebra with its module topology.
Use a measurable structure and a measure on \(A\), the Borel structures on
\(B\) and the ambient unit group, and a measure on the central quotient of
the latter. The slice algebra is locally compact and second countable.
The ambient unit group is locally compact, totally disconnected and second
countable.

Let \(h\) be a locally constant compactly supported test on \(A\), and let
\(D\) be a distribution whose test values are the iterated conjugation
average of \(h\) over the central quotient. Let \(U\subset B\) be clopen
and stable under \(B^\times\). Assume the ambient saturation \(A^\times U\)
is closed, the conjugation map \(A^\times\times U\to A\) is open, and every
ambient unit transporting two points of \(U\) lies in \(B\). Use Haar
measure \(dg\) on \(A^\times\) and additive Haar on \(B\). Suppose the
volume test pushforward \(P\) for their product on \(A^\times\times U\)
gives \(D\circ P=dg\otimes T\).

Extend \(T\) to \(B\) by restriction of tests to \(U\). The Fourier transform
on \(B\) uses a continuous nontrivial unitary additive character of \(F\),
a symmetric nondegenerate \(F\)-bilinear form invariant under \(B^\times\),
and the additive Haar on \(B\). `SliceAverageFourierSupportStatement`
places the transform of the extended distribution in the closure in \(B\)
of the \(B^\times\)-conjugation saturation of a compact set of \(B\).

Use the finite slice test family \(b_i\) for \(h\) and take the compact
set \(K\) to be the union of the supports of their Fourier transforms.
For a test \(f\) vanishing on the closure of the \(B^\times\)-saturation
of \(K\), its transformed restriction to the slice pairs to zero with
every restricted conjugate of \(h\). Expand the restricted conjugate in
slice conjugates of the \(b_i\). Fourier transposition and the invariant
pairing give integrands involving \(f\) times conjugates of the transforms
of \(b_i\), which vanish pointwise.

To evaluate \(T\) on the transformed restriction of \(f\), tensor the
restriction with a unit-group test of Haar integral one and apply \(D\) to
the volume pushforward. For each fixed coset in the quotient by the center,
the pushforward identity and Fubini identify the inner evaluation with an
integral of the vanishing slice pairings. Thus the original iterated
average has value zero.

This implements Harish-Chandra's support argument in *Admissible invariant
distributions on reductive p-adic groups*, AMS, 1999, Lemma 6.8, printed
pp. 40–41, with Fourier transposition for the supplied Haar normalization.
