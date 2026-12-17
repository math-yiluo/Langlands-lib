# Pointed monodromy of the twisted Weyl cover

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §1.3.6, pp. 11–12, describes a pointed torsor for the twisted Weyl group by a homomorphism to a semidirect product. Sections 1.4.4 and 1.6.2, pp. 13–15, use this homomorphism to describe the regular centralizer torus. This module formulates the construction over a field point for a [twisted toral cover](ToralTwist.md) with its [Weyl action](ToralTwistWeyl.md).

## Conventions

For a field point $r:\operatorname{Spec} F\to S$ and an extension $\Omega/F$, `geometricTest r Ω` is $T=\operatorname{Spec}\Omega$ over $S$ by way of $r$. `geometricProjection` is the map to the original test, and `geometricGalois r σ` is induced by $\sigma\in\operatorname{Aut}_F(\Omega)$. Precomposition gives a left Galois action on points over $T$.

Let $s$ be a geometric frame of the right outer torsor $\rho$ under $D$, and $x$ a geometric Cartan point. Write $w_s$ for the section of the twisted Weyl group corresponding to $w$ in the frame $s$. For a homomorphism $\pi$ into the [semidirect product](WeylAction.md), `W.IsPointedMonodromy r s x π` means that $\pi(\sigma)=(w_\sigma,d_\sigma)$ satisfies
$$
 \sigma s=s d_\sigma,\qquad \sigma x=(w_\sigma^{-1})_s\cdot x.
$$
The Weyl scheme acts on the left. In a constant frame the formula is the right action on points by precomposition with the Weyl action on functions, as in [local monodromy](Local/Monodromy.md). The frame equation determines the outer component even if the action of $D$ on the root datum has a kernel.

## Statements

Work over a scheme over a field $k$ in good characteristic for a reduced root datum with finite root set and finite free lattices. `PointedOrbitStatement` says that over a separably closed field point of the regular open there exist a frame and a lift, and that in each frame the Weyl labels act simply transitively on the lifts. This is the geometric point form of the Weyl torsor property. An étale cover with frames splits over a separably closed point. In a frame the chart equations for the quotient and regular open reduce the assertion to [regular points of the split quotient](ToralRegularPoints.md).

`PointedMonodromyStatement` concerns a regular point over $F$ and any separably closed extension $\Omega/F$. For each frame and lift above this point it asserts existence and uniqueness of a homomorphism with the two displayed properties. To see the group law, the change of frame sends a label $v$ to $d_\sigma(v)$ under $\sigma$. The translate by $\sigma\tau$ of $x$ therefore has label
$$
 d_\sigma(w_\tau^{-1}) w_\sigma^{-1}
   = (w_\sigma d_\sigma(w_\tau))^{-1}.
$$
Together with $d_{\sigma\tau}=d_\sigma d_\tau$ this is exactly the semidirect product rule. These statements concern abstract homomorphisms. Continuity, the identification of a particular torus and the action on its characters are separate assertions.
