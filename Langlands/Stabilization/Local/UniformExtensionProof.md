# Proof of uniform realization of local Galois extensions

`Langlands.Stabilization.Local.uniformExtension` proves
`UniformExtensionStatement`, the number-field case of the lemma in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.3.6,
printed p. 1170 (PDF p. 609). The proof follows the polynomial construction
there. It supplies the local argument for the last assertion about sufficiently
small perturbations. All completion isomorphisms are over the specified base
completion, with the canonical maps described in `UniformExtension`.

## A polynomial and a neighborhood at each place

Over a completion \(k=F_v\), let \(E/k\) be the given Galois extension.
The minimal polynomial of a primitive element is separable, splits in \(E\),
and has degree \([E:k]\). Multiply it by distinct factors \(X-a\) with
\(a\in k\), avoiding all the roots already present, until the degree is \(d\).
The resulting monic separable polynomial \(f\) still has splitting field \(E\).

Work in a normed algebraic closure \(L\) of \(k\). At a finite place the norm
is the spectral norm extending the valuation norm. At an infinite place use
the completion embedding into \(\mathbb C\), extended to \(L\), and pull back
the complex norm. For a \(k\)-automorphism \(\sigma\) of \(L\), its restriction
to \(k(x)\) is bounded because this space has finite dimension over the complete
field \(k\). Applying the bound to \(x^n\) for all \(n\) gives
\(\|\sigma x\|\leq\|x\|\).

Choose disjoint balls of a common positive radius about the roots of \(f\).
The estimate `exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt` gives a
coefficient neighborhood such that every monic \(g\) of degree \(d\) in this
neighborhood has a root in each ball. Since \(f\) has \(d\) distinct roots
and \(g\) has at most \(d\), the resulting matching exhausts the roots of
\(g\). The norm bound and uniqueness in each ball show that the matching
commutes with every \(\sigma\). Thus the two root sets have the same
pointwise stabilizer. Infinite Galois correspondence identifies the subfields
they generate in \(L\). Uniqueness of splitting fields now shows that the
given \(E\) is a splitting field for \(g\) as well.

## Approximation and completion

Apply `AdelicFunctoriality.exists_algebraMap_mem_open` to each coefficient
below the leading term, with the indicated open balls at the prescribed
places and the entire field at every other infinite place. With these
coefficients and leading coefficient one we obtain a monic polynomial
\(g\in F[X]\) of degree \(d\). In degree zero this gives \(1\).

Set \(K\) equal to its splitting field over \(F\). This is a finite Galois
extension in characteristic zero. Its Galois group acts faithfully on the
set of distinct roots, so \([K:F]\leq d!\).

For **each** \(w\mid v\), projection of the surjective completion tensor
map gives a surjection
\[
  F_v\otimes_F K\longrightarrow K_w,\qquad x\otimes y\longmapsto xy
\]
using the canonical embeddings. The polynomial splits in \(K_w\) by scalar
extension. Its roots there generate the image of \(K\) over \(F\), so the
\(F_v\)-algebra they generate contains every product in the display and
hence every element of \(K_w\). Thus \(K_w\) and the prescribed local
extension are splitting fields of the same polynomial over \(F_v\).
Composing their isomorphisms to the canonical splitting field gives the
required \(F_v\)-isomorphism.
