# Tate's homomorphism theorem away from the characteristic

`Langlands.AbelianVariety.TateTheoremStatement` states that for abelian varieties \(A,B\) over a finite field \(k\) and a prime \(\ell\) invertible in \(k\), the canonical comparison

\[
\mathbb Z_\ell\otimes_{\mathbb Z}\operatorname{Hom}_k(A,B)
\longrightarrow \operatorname{Hom}_{\mathbb Z_\ell[\operatorname{Gal}(\bar k/k)]}
(T_\ell A,T_\ell B)
\]

is an isomorphism. The proposition asks for a linear equivalence taking \(1\otimes f\) to the induced map \(T_\ell f\) for every homomorphism \(f\). By linearity this specifies the comparison on all pure tensors, which generate the source. `tateModuleHomGal` is the submodule of linear maps commuting with the action of each Galois element. The Tate modules, Galois actions and maps induced by group-scheme homomorphisms use the corresponding WeilConjectures definitions.

Tate states the integral comparison in *Endomorphisms of abelian varieties over finite fields*, §1, equation (1) and the Main Theorem, p. 134 (PDF p. 1), source `tate-1966-endomorphisms-abelian-varieties`. Kottwitz uses it in *Points on some Shimura varieties over finite fields*, Lemma 10.7, p. 406 (PDF p. 34), source `kottwitz-1992-points-shimura-finite-fields`.
