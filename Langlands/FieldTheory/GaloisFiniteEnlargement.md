# Finite enlargement of a Galois extension

`exists_galois_finite_enlargement` constructs a Galois extension \(E/k\) containing
compatible copies of \(K\), \(K_0\) and \(K_1\) when \(K/k\) is Galois,
\(K_0/k\) is finite separable and \(K_1/K\) is finite separable. The extension
\(E/K\) is finite even when \(K/k\) is infinite. The embeddings of \(K_0\) and
\(K_1\) agree on a specified common intermediate field \(\ell\).

The proof works inside an algebraic closure of \(K_1\). It takes a primitive
element of \(K_1/K\) and embeds \(K_0\) over \(\ell\). The image of this element and the image of \(K_0\)
generate a finite separable extension of \(k\). Let \(M\) be its normal
closure. The compositum of \(M\) and \(K\) is Galois over \(k\), and a
primitive element of \(M/k\) generates the compositum over \(K\).
The embeddings of \(K_0\) and \(K_1\) restrict to this compositum.
