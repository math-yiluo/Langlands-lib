# The resolvent wave in the joint graph

Let \(J\) be the inclusion of the closed joint graph of the operators
\(X_i\) into the Hilbert space, and put \(S=JJ^\dagger\).
`waveLift` lifts the displacement of the resolvent wave for initial data
\(S^3v\) by applying \(J^\dagger\) to the displacement on the image of
\(S^2\). The identity \(JJ^\dagger=S\) and commutation of the wave with
\(S\) identify its first coordinate with the wave on \(S^3v\).
The lifted velocity and acceleration are time derivatives in the graph
because \(J^\dagger\) is bounded.

For \(u\) the lifted displacement and \(w\) any element of the graph,
the scalar wave equation gives
\[
\langle Jw,Ju''\rangle
=(b-1)\langle Jw,Ju\rangle-\sum_i\langle X_iw,X_i u\rangle .
\]
The proof uses the adjoint to express the pairing with \(Jw\) as a graph
inner product, which decomposes into the first-coordinate pairing and the
sum over weak derivative coordinates.

On the common domain the resolvent inverts \(1-\sum_i X_i^2\).
Iterating this identity places every element of that domain in the range
of each power of \(S\). The lift starts at the corresponding joint graph
element by injectivity of \(J\), and its initial velocity is zero.
