# A fixed abelian Tate summand by specialization

`Langlands.Ngo.Support.strictLocalTateSplitting` proves
[`StrictLocalTateSplittingStatement`](StrictLocalTateSplitting.md).
Let $t$ be the closed point of the strictly henselian local spectrum
$X$ and $s$ any point. Write $G,H$ for the geometric group fibres at
$t,s$ and $T$ for the Tate space over $\overline{\mathbf Q}_\ell$.
Denote the two Chevalley projections on Tate spaces by
$$
  p:T(G)\longrightarrow T(A),\qquad r:T(H)\longrightarrow T(D).
$$
For every linear section $\beta$ of $p$, the proof exhibits the image
of $r\sigma\beta$ as a trivial direct summand of $T(D)$, where $\sigma$
is specialization in the supplied Tate coordinates.

## A single specialization for all the fibres

[`FiberGalois.section_specialization`](../../AlgebraicGeometry/CondensedQbarGaloisProof.md)
extends a lift of the geometric closed point in a weakly étale object
to a section over $X$ and evaluates it over $s$. The resulting lift is
fixed by $\Gamma=\operatorname{Aut}_{\kappa(s)}(\overline{\kappa(s)})$.
In `TateSplitting.specialize`, `FiberGalois.specialize` gives the natural
transport of germs $\alpha:F_t\to F_s$ between the coefficient fibre
functors. For each coefficient module $M$, its component satisfies
$\rho(g)\alpha_M=\alpha_M$ for the action on $F_s(M)$ induced by germs.
Thus the choice of $\alpha$ precedes the choices of the group and module.

Let $e:T(G)\simeq F_t(M)$ and $e':T(H)\simeq F_s(M)$ be the given
identifications. In `TateSplitting.fibers` set
$$
  \sigma=(e')^{-1}\alpha_M e,\qquad
  \pi(g)=(e')^{-1}\rho(g)e'.
$$
Write $\omega,\eta$ for the pullbacks along $e,e'$ of the two fibre forms
of the same alternating coefficient pairing. By
[`condensedQbarPairing`](../../AlgebraicGeometry/CondensedQbarPairingProof.md),
transport of germs preserves these forms. By
[`condensedQbarGalois`](../../AlgebraicGeometry/CondensedQbarGaloisProof.md),
the form at $s$ is invariant. In Tate coordinates we therefore have
$$
  \eta(\sigma x,\sigma y)=\omega(x,y),\qquad
  \eta(\pi(g)u,\pi(g)v)=\eta(u,v),\qquad \pi(g)\sigma=\sigma.
$$

## Descending the action

Smoothness of relative dimension $d$ persists under base change, and
geometric connectedness gives connectedness of both fibres. They are
quasi-compact by `GroupScheme.quasiCompact_of_smooth_connected`.
`TateSplitting.geometric` uses
[`chevalleyDimensionFormula`](../../AbelianScheme/GeometricChevalleyProof.md)
to obtain the abelian dimensions required by
[`geometricChevalleyTate`](../../AbelianScheme/GeometricChevalleyTateProof.md).
The latter gives linear sections for $p$ and $r$. Exactness at $T(H)$
identifies $\ker r$ with the affine Tate image, which is the radical of
$\eta$ by the polarization hypothesis.

In `TateSplitting.descend`, if $x\in\ker r$, then
$\eta(\pi(g)x,\pi(g)y)=\eta(x,y)=0$ for all $y$. Surjectivity of
$\pi(g)$ gives $\pi(g)x\in\ker r$. Choose a linear section $j$ of $r$
and put $\tau(g)=r\pi(g)j$. Since $x-jrx\in\ker r$, we have
$$
  r\pi(g)x=\tau(g)rx.
$$
Together with $rj=1$, this proves the identity and multiplication laws
for $\tau$. Evaluating equivariance at $jz$ determines $\tau(g)z$ for
every $z$, proving uniqueness independently of $j$.

## The summand for each lift

Fix any section $\beta$ of $p$ and set $i=r\sigma\beta$. Equivariance
gives $\tau(g)i=r\pi(g)\sigma\beta=i$. For injectivity and the stable
complement, `TateSplitting.geometric` applies
[`geometricTateSpecialization`](GeometricTateSpecializationProof.md).
Indeed, for the induced nondegenerate forms $a,c$ on $T(A),T(D)$,
$$
 c(iu,iv)=\eta(\sigma\beta u,\sigma\beta v)
         =\omega(\beta u,\beta v)=a(u,v).
$$
Thus $i$ is injective and $c$ restricts nondegenerately to its image.
The right orthogonal of the image is a complement. The three identities
in Tate coordinates and equivariance of $r$ give the hypotheses for
stability of this complement under $\tau$.

This is the argument of Ngô Bảo Châu, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Lemma 7.7.5, p. 130,
using the radical condition of §7.1.4, pp. 111–112. The theorem takes
the polarized fibre identifications as hypotheses. Constructing them
for a particular relative Tate sheaf is a separate comparison. The
Galois action here is an abstract linear representation.
The registered source is `ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
