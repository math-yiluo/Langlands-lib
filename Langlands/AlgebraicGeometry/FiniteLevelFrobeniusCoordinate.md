# Cyclic coordinates on a split finite level of the geometric fibre

Let \(K/k\) be a finite extension of finite fields, \(d=[K:k]\), and
\(p_K\colon X\times_k\operatorname{Spec}K\to X\) the projection. Given a section
\(s\) of \(p_K\), `Langlands.ProEtale.finiteLevelCoordinate` takes a point \(y\)
of the finite level to the unique class \(i\in\mathbf Z/d\mathbf Z\) with
\(y=\operatorname{Fr}_K^i(s(p_K(y)))\). The coordinate is locally constant,
vanishes on the section, and increases by one under geometric Frobenius.

The Galois action theorem `isGaloisAction_finiteLevelFrobeniusPow` gives existence
of a power carrying the section to \(y\). For uniqueness, each translated
section is an open immersion because \(p_K\) is étale. If two translates
agree on a point of \(X\), the map from its residue-field spectrum factors
through both translates. Composing with \(p_K\) identifies the two
factorizations over \(X\). Composing instead with the map to
\(\operatorname{Spec}K\) compares the two automorphisms after a field embedding,
which is injective. The order of geometric Frobenius is \(d\), since it is the
inverse of arithmetic Frobenius, whose order Mathlib computes in
`FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic`. The coordinate fibres are the
open images of the translated sections, and the action steps follow from the
composition law for `finiteLevelGaloisMap`.

The finite-level base change and Galois action are from
`WeilConjectures.WeilSheaf.CondensedModelFiniteLevel` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
