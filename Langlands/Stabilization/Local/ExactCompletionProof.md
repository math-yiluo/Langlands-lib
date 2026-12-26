# Proof of exact realization over a decomposition field

`Langlands.Stabilization.Local.ExactCompletion.realize` proves
`ExactCompletion.Statement`. We follow the field changes in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1249–1250. We retain the notation of the statement.

First `RealizeExtension.realize` gives the enlargement \(N\) and an
embedding \(\iota:S\to N_w\) over \(F_p\) for every \(w\mid p\).
Fix one such \(w\). Use `DecompositionBase.restrict` with \(N/F\) and
\(w\) to get the place \(t\) of the decomposition field \(K\), the
isomorphism \(b:K_t\simeq F_p\) over \(F_p\), and uniqueness of the
place \(w\) above \(t\).

To change the base in `local_image`, put \(A=F_p\), \(B=K_t\),
\(C=N_w\). Give \(S\) its \(B\)-algebra structure through \(b\).
The scalar tower \(A\to B\to C\) and the fact that the map \(A\to B\)
is inverse to \(b\) make \(\iota\) a \(B\)-algebra map. Call its field
range \(R\). The isomorphism \(S\simeq R\) commutes with \(b^{-1}\)
on the base. Transport of the Galois property and of the degree along
this square gives \(R/B\) Galois and \([R:B]=[S:A]\).

Apply `LocalSubfield.descend` to \(N/K\) and \(R\). This gives the
tower \(K\to L\to N\), the unique place \(q\) above \(t\), the
description of \(L\) by membership in \(R\), and an isomorphism
\(a:L_q\simeq R\) over \(B\) compatible with the embedding of \(L\)
into \(N_w\). In particular \([L:K]=[R:B]\). Compose \(a\) with the
inverse of \(S\simeq R\) to obtain \(e:L_q\simeq S\). Its restriction
to the base is \(b\), and applying \(\iota\) recovers \(a\) followed
by inclusion.

Finally `compare_actions` uses
`Langlands.Global.Harris.MackeyCompletion.autEquiv`. Uniqueness of
\(q\) identifies the local automorphisms of \(L_q/K_t\) with the
global ones of \(L/K\) by restriction. Take the inverse and conjugate
by \(e\). The equality of the base maps ensures that the conjugates
fix \(F_p\), and conjugation by \(e^{-1}\) gives the inverse. The
restriction formula `autEquiv_apply` now gives
\(\pi(g)e(x)=e(gx)\) for \(x\in L\).
