# The radical integral of a parahoric order slice

Over a nonarchimedean local field with a supplied uniformizer, fix a
standard parabolic \(P=LU\), a parahoric \(I_C\), a determinant slice in
its order, and a permutation matrix \(r\).
`parahoricOrderSliceRadicalTerm` computes the un-averaged constant term on
the Levi for the slice pulled back by \(x\mapsto r x r^{-1}\). At a point
\(\ell\) for which \(r\ell r^{-1}\) belongs to the slice, the result is
\([K:I_C]\) times the volume of \(U\cap r^{-1}I_Cr\) times
\[
  \delta_P(\ell)^{1/2}
  \left(\prod_{i<j}|\det\ell_i|_F^{n_j}\right)^{-1}.
\]
The constant term is zero at the other Levi points. The measure on \(U\)
gives \(U\cap K\) volume one.

Writing \(u=1+X\) yields \(\ell u=\ell+\ell X\). The determinant of
\(\ell u\) equals that of \(\ell\). Since the permutation relabels matrix
entries, the order condition on \(\ell u\) is equivalent to the order
conditions on its diagonal part \(\ell\) and on \(1+\ell X\). The latter
has determinant one and thus belongs to the conjugated parahoric precisely
when it belongs to its order. Taking the preimage volume of this radical
lattice under `radicalLeftScale` gives the displayed reciprocal
determinant factor. The index comes from `parahoricOrderSliceTest` and
the half modulus comes from `radicalConstantTerm`.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires: un lemme fondamental*, Canadian Journal of Mathematics 43 (4)
(1991), 852–896, Lemma IV.4, pp. 865–866.
