# Proof of realization of the local tower

`Langlands.Stabilization.Local.FieldTower.realize` proves
`FieldTower.Statement`. It implements the base change of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, pp. 1249–1250, for the tower of local fields used on
pp. 1252–1253.

Use the given \(f:F_p\to K\) and the structure map \(K\to S\) to
regard \(S\) as a finite extension of \(F_p\). By
`RealizeExtension.realize` there is a finite Galois enlargement
\(M/F\) of \(E\) inside \(\Omega\). Choose \(w\mid p\) in \(M\) and
an \(F_p\)-embedding \(\iota:S\to M_w\). Write \(B\) for the
decomposition field of \(w\). By `DecompositionBase.restrict` the
place \(t\) below \(w\) on \(B\) has unique prolongation to \(M\),
and \(B_t\) is isomorphic to \(F_p\) over \(F_p\).

The map \(B\to M\to\Omega\) makes \(\Omega\) an algebraic closure
of \(B\), since algebraicity over \(F\) implies algebraicity over
\(B\) (the private lemma `closure`). Present the same subfield \(M\)
of \(\Omega\) over \(B\), using that \(M/B\) is still finite Galois.
This gives \(N\), so the place \(w\) lies over \(t\) in \(N\), it is
the only such place, and every element of \(E\) lies in \(N\). The
residue primes of \(t\) and \(p\) agree by `residuePrime_eq`.

Let \(\ell\) be the residue characteristic of \(p\). The canonical
completion map \(c:F_p\to B_t\) is surjective, since \(c\circ\beta\)
is the identity of \(B_t\) for the given \(F_p\)-isomorphism
\(\beta:B_t\to F_p\): as \(\beta\) is \(F_p\)-linear,
\(\beta(c(x))=x\) for \(x\in F_p\), so \(\beta(c(\beta(y)))=\beta(y)\)
and \(c(\beta(y))=y\) by injectivity of \(\beta\).
`RelativeWeilGroup.completionPadicAlgHom` is \(c\) as a
\(\mathbf Q_\ell\)-algebra homomorphism; being injective and
surjective, it gives the \(\mathbf Q_\ell\)-isomorphism \(b\).

Define \(g:K\to M_w\) by composing \(K\to S\) with \(\iota\). It is
\(\mathbf Q_\ell\)-linear since \(f\) is and \(\iota\) respects the
canonical map \(F_p\to M_w\), which is
`RelativeWeilGroup.completionPadicAlgHom` for \(w\). The scalar tower
of completions \(F_p\to B_t\to M_w\) identifies \(gf\) with \(b\)
followed by the map \(B_t\to M_w\). Finally \(\iota\) is a
\(K\)-algebra homomorphism for the structure on \(M_w\) defined by
\(g\).
