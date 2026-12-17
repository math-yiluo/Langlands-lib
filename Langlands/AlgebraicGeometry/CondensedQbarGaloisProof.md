# Galois actions and the fixed image of specialization

`Langlands.AlgebraicGeometry.condensedQbarGalois` proves
[`CondensedQbarGaloisStatement`](CondensedQbarGalois.md). Fix a prime
$\ell$ and a scheme $X$ with Noetherian underlying space. Write $F_x$ for
the geometric fibre functor on modules over the condensed
$\overline{\mathbf Q}_\ell$ on the small pro-étale site. Let $\Phi_x$ be
the site point determined by $\bar x=\operatorname{Spec}\overline{\kappa(x)}\to X$.

## From germs to a representation

A morphism $f:\Phi_s\to\Phi_t$ acts on lifts in the reverse direction,
$f_U:\Phi_t(U)\to\Phi_s(U)$. By
[`condensedQbarSpecialization`](CondensedQbarSpecializationProof.md)
there is a unique natural linear transformation $T_f:F_t\to F_s$ with
$$
  T_{f,M}(\operatorname{germ}_{t,a}m)
    =\operatorname{germ}_{s,f_U(a)}m
$$
for every module $M$, lift $a$ and section $m$ over $U$.
`TransportsGeometricGerms.comp` applies this identity twice. Thus for
$k:\Phi_t\to\Phi_x$, uniqueness gives $T_{k\circ f}=T_f\circ T_k$.
The identity transformation transports germs along the identity point map.

For $g\in\operatorname{Aut}_{\kappa(x)}(\overline{\kappa(x)})$, the point
map $p_g$ sends a lift $a$ to $a\circ\operatorname{Spec}(g)$. With
$gh=g\circ h$, the lift for $gh$ is
$a\circ\operatorname{Spec}(h)\circ\operatorname{Spec}(g)$.
Consequently $p_{gh}=p_h\circ p_g$ as site point maps and
$$
  T_{p_{gh}}=T_{p_g}\circ T_{p_h},\qquad T_{p_1}=\mathrm{id}.
$$
The components $\rho_M(g)=T_{p_g,M}$ define the required abstract linear
representation. Uniqueness of transport determines each component and
hence the entire representation. For $a:M\to N$, naturality of the same
$T_{p_g}$ gives $F_x(a)\rho_M(g)=\rho_N(g)F_x(a)$.
For a geometric form $B$ induced by an alternating coefficient pairing,
apply the transport identity of
[`condensedQbarPairing`](CondensedQbarPairingProof.md) to $p_g$ with
$B$ at both ends. This gives $B(\rho_M(g)v,\rho_M(g)w)=B(v,w)$.

## Evaluating sections

Now let $X=\operatorname{Spec}R$ for a strictly henselian local ring,
$t$ its closed point and $s$ any point. For a weakly étale $U\to X$,
`ProEtaleSpecialization.extend` and `ProEtaleSpecialization.extend_unique`
extend each lift $a$ of $\bar t$ to a unique section $l_a:X\to U$.
For $u:U\to V$ over $X$, both $u\circ l_a$ and $l_{u\circ a}$ extend
$u\circ a$, so they agree. Hence $a\mapsto l_a\circ\bar s$ is natural
in $U$ and defines $f:\Phi_s\to\Phi_t$ in `FiberGalois.section_specialization`.

Every $g$ over $\kappa(s)$ fixes the structural map $\bar s\to X$ under
precomposition. It therefore fixes each lift $l_a\circ\bar s$.
`point_fixed` gives $f\circ p_g=f$, so uniqueness of transport yields
$T_{p_g}\circ T_f=T_f$. Evaluating at $M$ proves that $\rho_M(g)$ fixes
every vector in the image of $T_{f,M}:F_t(M)\to F_s(M)$.

This isolates the coefficient argument behind the use of the closed fibre
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.1,
pp. 125–126, and the polarization argument in Lemma 7.7.5, p. 130.
Identifying the fibres with Tate spaces and proving injectivity and the
existence of a stable complement are separate geometric and linear algebra
steps.
