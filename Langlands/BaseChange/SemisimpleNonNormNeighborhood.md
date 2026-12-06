# Regular non-norms near a semisimple non-norm

The theorem `exists_clopen_neighborhood_regular_nonNorm` isolates a semisimple
non-norm in an invariant clopen matrix neighbourhood whose regular semisimple
units are all non-norms. It applies to cyclic finite reduced coefficient
algebras over locally compact complete nonarchimedean fields of characteristic
zero. The result is the general linear local exclusion used in the vanishing
argument of Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter I, Lemma 3.6, p. 26.

Let \(s\) denote the given matrix, \(C\) its centralizer algebra, and \(l\) the
cyclic degree. The derivative of the \(l\)-th power map on \(C\) at \(1\) is
multiplication by \(l\). The inverse function theorem shows that every element
near \(1\) is the \(l\)-th power of a unit of \(C\). In the invariant clopen
neighbourhood furnished by `exists_clopen_neighborhood_conjugate_into_slice`,
each element is conjugate to \(s+z=s(1+s^{-1}z)\) with \(z\) sufficiently small
in \(C\). Thus each element in the neighbourhood is conjugate to \(s b^l\)
for a unit \(b\) of \(C\).

If \(s b^l\) is regular semisimple and a norm, twisted conjugation gives a
representative \(d\) whose cyclic norm equals the base change of \(s b^l\).
The formula for the automorphism acting on a cyclic norm shows that \(d\)
commutes with this base-changed matrix. The image of \(b\) also commutes
with it. The regular centralizer over the finite reduced algebra is
commutative, so \(d\) commutes with the image of \(b^{-1}\). Multiplying \(d\)
by that image gives an element whose norm is \(s\) after base change.
