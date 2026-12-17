# Pullback of the map from compatible roots to the Tate line

[`Langlands.Geometry.kummerTate`](KummerTateProof.lean) proves
[`KummerTateStatement`](KummerTate.md). It compares the compatible roots
used in the Kummer construction of the first Chern class with the condensed
Tate line. The proof checks the comparison at each finite level over
\(\mathbf Z_\ell\) and then extends scalars.

## The cone of compatible roots

Write \(R_Z\) for the inverse limit of the kernels of the
\(\ell^n\)-power maps on \(\mathbf G_m\) on the small pro-étale site of
\(Z\). Write \(M_{Z,n}\) for the sheafification of the presheaf of
\(\ell^n\)-th roots of unity. The projection \(p_{Z,n}\) (`pr`) from
\(R_Z\) to \(M_{Z,n}\) includes the inverse of the canonical isomorphism
from the sheafified roots to the kernel.

For \(g:X\to Y\), let \(c_n:g^*M_{Y,n}\to M_{X,n}\) be the canonical
map on roots. The maps `leg` are
\[
  d_n=c_n\circ g^*p_{Y,n}:g^*R_Y\longrightarrow M_{X,n}.
\]
The maps \(c_n\) commute with raising roots to the \(\ell\)-th power.
Together with `pr_transition` this gives `leg_step`. To form `rootCone`,
compose each \(d_n\) with the isomorphism to the kernel. One can check the
cone equation after inclusion into \(\mathbf G_m\) since the kernel arrow
is monic. There `transition_inc` and `rootsOfUnityTransition_ι` identify
both transitions with the same power map.

The limit lift `pullRoots` gives \(a:g^*R_Y\to R_X\). Composing its
projection equation with the inverse kernel comparison gives
\(p_{X,n}\circ a=d_n\) (`pullRoots_pr`). Any two solutions agree on
every kernel projection by cancellation of that isomorphism, hence agree
by `limit.hom_ext`. This construction needs only the universal property
of the target limit.

## Integral and rational comparisons

For prime \(\ell\), let \(F_Z\) be the free module functor on abelian
sheaves for the condensed coefficient \(\mathbf Z_\ell\). Let
\(i_Z:F_Z R_Z\to T_Z\) denote `integral`, where
\(T_Z=\varprojlim_n F_Z M_{Z,n}\). Its defining cone gives
\(\pi_{Z,n}\circ i_Z=F_Z(p_{Z,n})\) by `limit.lift_π` (`integral_pr`).

Suppose \(Y\) is over a field in which \(\ell\) is nonzero. Each \(c_n\)
is then an isomorphism, and `preservesLimit_upperStar_tateModuleSystem`
gives preservation by pullback of the limit of the underlying abelian
sheaves of the integral module tower. Write \(b:g^*T_Y\to T_X\) for
the resulting comparison and \(e:g^*F_Y\cong F_Xg^*\) for the free
module comparison. The identity proved by `tower_square` in this case is
\[
  b\circ g^*i_Y=i_X\circ F_X(a)\circ e_{R_Y}.
\]
Indeed, after projection to level \(n\), the left side becomes
\(F_X(c_n)\circ e_{M_{Y,n}}\circ g^*F_Y(p_{Y,n})\) by
`upperStarLimitFreeTowerIso_hom_comp_π` and `integral_pr`. Naturality of
\(e\) turns this into \(F_X(d_n)\circ e_{R_Y}\), which is also the
projection of the right side by `pullRoots_pr`. The lemma
`projection_square` performs this calculation, and the projections jointly
determine a map into \(T_X\).

Finally `tower_extend` transports the identity along a map of commutative
condensed rings. The comparison between pullback and scalar extension
is natural in \(i_Y\), and `CondensedRing.pullIso_hom_app_free_comp`
identifies its effect on free modules. The lemma `extend_square` combines
these facts with naturality in \(a\) of the comparison between extending
a free module and forming a free module over the new ring. For \(\mathbf Z_\ell\to\overline{\mathbf Q}_\ell\),
the resulting maps are `rational` and the comparison on the target is
`upperStarTateTwistOneIso` from `WeilConjectures.TateTwist.TateModuleUpperStar`.
This proves `rational_naturality`. Scalar extension acts on the integral
limit itself, so the argument requires no preservation of inverse limits
by extension of scalars.
