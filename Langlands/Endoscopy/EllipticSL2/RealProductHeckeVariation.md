# Varying the Hecke correction with finite local factors fixed

Let \(\psi\) be a Hecke character of a number field \(K\), let \(d\in K\),
and let \(x\) be a unit of \(K[\sqrt d]\). For a finite set \(T\) of finite
places, `heckeFibre ψ T x` consists of those units \(y\) such that

* \(y/\bar y=x/\bar x\),
* for every \(v\in T\), both \(\psi_v(Ny)=\psi_v(Nx)\) and
  \(|Ny|_v=|Nx|_v\), with \(N\) the quadratic norm.

Take a nonempty finite family of distinct real places \(r\) at each of
which \(d\) is nonsquare. Write \(C\) for `heckeComplement ψ r`, which
includes all unselected infinite places as well as every finite place.
`heckeComplement_finite_iff` gives the dichotomy
\[
  C(\texttt{heckeFibre}\ \psi\ T\ x)\text{ is finite}
  \quad\Longleftrightarrow\quad
  \forall i,\ \psi_{r_i}\circ N_i=1 .
\]
In the trivial case \(C=1\) everywhere. Otherwise `exists_heckeFibre_avoid`
provides a lift with correction outside any prescribed finite set.
The conclusion concerns the whole complementary product. When the selected
places omit an infinite place, the conclusion alone does not locate the
variation in the finite part.

## Derivation

This is a consequence of weak approximation and the scalar comparison in
`RealProductHeckeScalar`. At each \(v\in T\) consider the two continuous
complex characters on \(K_v^\times\) given by \(\psi_v\) and the absolute
value. The local multiplicative group is locally compact and totally
disconnected. The van Dantzig theorem and
`isOpen_ker_of_continuous_complex_character` give an open common kernel.
Its image under the open inclusion into \(K_v\) is a neighbourhood of
one. For any global scalar \(a\) in these neighbourhoods, \(xa\) belongs
to the fibre since \(N(a)=a^2\).

If the image of the fibre is finite, then so are the possible ratios
\(C(x)/C(xa)\). These ratios equal the selected scalar product \(P\)
evaluated on a dense set by `dense_realScalars`. A finite set is closed,
so the entire image of \(P\) is finite. Taking absolute values of the
scalar coordinates preserves their squares. Thus the same image is
obtained by parametrizing each coordinate by a real exponential, and
`heckeScalarProduct_preconnected` proves it is connected. A finite
connected subset of \(\mathbb C^\times\) containing one is a singleton.
Now `heckeComplement_scalar_iff` gives the required triviality. The
reverse implication uses `heckeComplement_trivial`.
