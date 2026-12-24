# Realizing the local tower with compatible embeddings

`Langlands.Stabilization.Local.FieldTower.Statement` concerns the
change of base in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.9, pp. 1249–1250, with the local extension
chosen on pp. 1252–1253. In that application \(K\) is the local
splitting field \(K_0\) and \(S\) is the auxiliary field \(E_0\)
chosen for the character.

Fix a number field \(F\), an algebraic closure \(\Omega\), a finite
place \(p\) over the rational prime \(\ell\), and a finite Galois
subextension \(E/F\) in \(\Omega\). Let \(K\) be a finite extension of
\(\mathbf Q_\ell\) with a specified \(\mathbf Q_\ell\)-embedding
\(f:F_p\to K\). Let \(S/K\) be any finite extension.

There is a number field \(B\) in the tower \(F\to B\to\Omega\), with
\(\Omega\) an algebraic closure of \(B\), and a finite Galois
subextension \(N/B\) in \(\Omega\) containing \(E\). There is a place
\(t\mid p\) of \(B\) with a unique place \(v\) of \(N\) above it.
The canonical map \(b:F_p\to B_t\) is a \(\mathbf Q_\ell\)-isomorphism.
There is a \(\mathbf Q_\ell\)-embedding \(g:K\to N_v\) such that
\[
 g f=(B_t\to N_v)b,\qquad
 \operatorname{Hom}_{K\text{-alg}}(S,N_v)\ne\varnothing,
\]
where \(g\) defines the \(K\)-algebra structure on \(N_v\).

In Lean, `padicFieldAt` uses the equality of the residue primes to
index both completions by the original \(\ell\). This puts all four
fields in a single diagram of \(\mathbf Q_\ell\)-algebras, as required
for the extension maps of local Weil groups. The layer \(N\) is
presented over \(B\) so that it can be used in a global Weil map system
for the new base.
