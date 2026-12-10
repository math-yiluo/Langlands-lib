# Weighted away Hecke traces and point counts

`cmHarrisTameHeckeAdelicElement_op_inv` identifies the ordinary adelic label
of the tame transporter associated to \(x\in G(\mathbb A_f^p)\). In the
opposite group, the product-level transporter has coordinates
\((1,\operatorname{op}(x^{-1}))\). Applying `smallCMArrowElement` takes the
inverse of its underlying element. In the ordinary local splitting the
coordinates are then \((1,x)\), as in `awayHeckeLabel`.

`cmHarrisAwayHeckePointCount` sums the normalized counts
`cmHarrisTameHeckePointCount` for these transporters, with the Hecke
coefficients mapped from the coefficient field into its completion.
`cmHarrisTowerFixedHeckeGaloisTrace_eq_awayPointCount` identifies this sum
with the alternating tower trace of the inserted labels and geometric
Frobenius at the conjugate place. It takes the normalized Lefschetz
identity for each double coset as a hypothesis.

The proof uses the linear map obtained by composing the Hecke action with
right composition by the fixed-vector Galois action and then taking the
trace. This expands each degree trace into unit-weight singleton traces.
After reindexing along `awayHeckeLabel`, the two finite sums are
interchanged. The singleton Hecke–Galois trace formula and the assumed
normalized Lefschetz identities then give the weighted point count.

`cmHarrisTowerFixedHeckeGaloisTrace_eq_awayPointCount_of_lefschetz` supplies
the singleton identities from `cmHarrisTameHeckeLefschetzNumber_eq_pointCount`
using the Frobenius correspondence Lefschetz formula. The special-fibre
categories use their standard derived categories. The generic derived
categories are the ones supplied for the tower trace.

This is the finite linear combination step in the passage from the
Lefschetz number of Kottwitz, *On the \(\lambda\)-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
§5, printed pp. 661–663, to the weighted Hecke fixed-point sum in
Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS 5
(1992), §§16 and 19, printed pp. 429–434 and 441–442.
