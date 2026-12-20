# Evaluation of the auxiliary embedding on loops

`Langlands.Ngo.Local.AuxiliaryLoopEvaluationStatement` gives the generic
coordinate formula for the map in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.9.5–6, pp. 51–52.

Work over an algebraically closed field \(K\) in good characteristic.
Use smooth affine commutative realizations of the two cameral root
functors, pulled back along the arc and its composite with the base map
induced by character restriction. The statement gives an embedding
\(j:H\to G\) over the disc and a smooth surjection \(G\to D(Q)\) to
the split torus of the root lattice. The image of \(j\) is the kernel
on every scheme test.

Let \(L\) be a field over \(K((t))\). Choose points \(y,y_1\) of the
generic covers over \(L\) such that \(y_1\) on toral polynomials agrees
with \(y\) after restriction. Write \(b\) for a geometric loop of \(H\).
The conclusion identifies the character evaluation of \(j(b)\) at
\(y_1\) with that of \(b\) at \(y\) precomposed with
\(Q\oplus X\to X,\ (q,x)\mapsto q+x\). Thus both sides use the maps
from the actual loops to the fixed Weil groups.
