# Local inflation at a chosen finite place

For \(i\le j\) write \(E=i.\mathrm{field}\), \(L=j.\mathrm{field}\).
The two scalar tower assumptions in `TateFiniteInflationStatement`
express compatibility with the base field and the embeddings in its
algebraic closure. At a finite place \(v\) of the base, let \(w,u\) be
the places selected by the same lift in \(E,L\). The first assertion
is that \(u\) lies over \(w\).

Let \(p:D_j\to D_i\) denote the quotient of local decomposition groups
and \(m=|\ker p|\). Write \(c_i,c_j\) for `Index.tateFinite` at these
levels, with values in the respective idèle groups. Let \(T\) include
an idèle of \(E\) into the idèles of \(L\), then retain just its \(u\)
coordinate, setting the remaining entries to one. The second assertion
is that there is an idèle cochain \(b\) on \(D_j\) satisfying
\[
 T(c_i(pd,pe))\,b(de) = b(d)\,(d\cdot b(e))\,c_j(d,e)^m .
\]

This is the finite-place input to the comparison of the second
components of Tate's classes in Kaletha, *Global rigid inner forms
and multiplicities of discrete automorphic representations*, §3.1.
The exponent comes from local inflation of fundamental classes. Under
the identification with the Galois groups of the completions, the local
kernel has order \([L_u:E_w]\), and multiplying the reciprocal of the
larger local degree by this order gives the reciprocal of the smaller
local degree. Retaining just \(u\) singles out the summand at the
chosen lift for the comparison on the decomposition group.
