# From compatible roots to the first Tate line

Let \(R_X=\varprojlim_n\mu_{\ell^n}\) in abelian sheaves on the small
pro-étale site of a scheme \(X\), for a prime \(\ell\). In `KummerTate.roots`
the finite roots are kernels of powers on \(\mathbf G_m\). The condensed
coefficient Tate module of WeilConjectures uses the sheafification of the
presheaf of roots. The projection `pr` includes the inverse of the canonical
comparison between the two models at each finite level. To construct the
cone, `inc_pow` identifies both power maps after inclusion into units, by
computing their values on sections. This gives `pr_transition` by cancellation.

For the free module object functor \(F_A\) on abelian sheaves, `integral` is
the map
\[
 F_{\mathbf Z_\ell}R_X\longrightarrow
 \varprojlim_n F_{\mathbf Z_\ell}\mu_{\ell^n}=T_\ell.
\]
Extending scalars and using the canonical free module comparison gives
`rational` from \(F_{\overline{\mathbf Q}_\ell}R_X\) to
\(\overline{\mathbf Q}_\ell(1)\), the object `tateTwistOne`.
The limit on the right is taken before extension of scalars.

`Langlands.Geometry.KummerTateStatement` specifies the projections of
`integral`. For any \(g:X\to Y\) with \(Y\) over a field in which \(\ell\)
is nonzero, it asserts existence and uniqueness of the map
\(g^*R_Y\to R_X\) inducing the canonical maps on all finite projections.
It also asserts that `rational` commutes with this map via the canonical
pullback isomorphisms for free modules and `tateTwistOne`.

This is a coefficient comparison for realizing the hyperplane class in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.5.1, p. 122.
It uses the Tate module and pullback conventions of
`WeilConjectures.TateTwist.ProEtale` and `WeilConjectures.TateTwist.TateModuleUpperStar`.
