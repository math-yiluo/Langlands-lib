# Absolute product in torus coordinates

Use the order of arguments of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.6.3, pp. 159–160. The endoscopic
point is $\delta_1$ and the twisted point is $\gamma$. Their roles are
called $\gamma$ and $\delta$ respectively in Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §2.7, p. 126.

## Dual coordinates

In the notation of I.2.2, pp. 31–32 and I.6.3, p. 160, the two lifts have
components
$$
 p=\widehat r_T\widehat n(\omega_T),\qquad
 q=\widehat r_{T,G'}\widehat n_{G'}(\omega_{T,G'})g_{\rm sc}.
$$
`WeilTorus` takes these lifts with their cocycle laws, the given torus
coordinates $t=pq^{-1}$, regularity, action and stabilization identities.
To check the cocycle law of $t$, expand both lifts at $wv$. The result is
$p(w)\,w(t(v))p(w)^{-1}\,t(w)$, whose two torus factors commute.
In adjoint coordinates the second lift satisfies
$q(w)\,w(s)=s\widehat\theta(q(w))$ while $p(w)$ is fixed by
$\widehat\theta$. Thus the torus action on $s$ gives
$t(w)s\widehat\theta(t(w))^{-1}$, so $(t,s)$ is a total cycle.
This calculation leaves the construction of the lifts from the endoscopic
datum and the character data separate.

## Product

`mwAbsolute` evaluates the absolute formula at the supplied matching regular
torus data, with the discriminant omitted. It uses the
[geometric cycle](PinnedTorus.md), the dual cycle above, the
[explicit product](RootFactor.md), the two values of the extended characters
and the pairing $P$ in the formula
$$
 \Delta_{II}\left(\widetilde\lambda_{\zeta_1}(\delta_1)^{-1}
 \widetilde\lambda_z(\gamma)\,P((V_T,\nu_{\rm ad}),(t,s))^{-1}\right).
$$
Regularity makes $\Delta_{II}$ a unit. `mwAbsolute_corrected` rewrites
it as the product with the division by two of Waldspurger's *Errata*, §2,
times the type 3 correction for this torus. This retains the same absolute
value of the transfer factor as a complex number, including its sign.

`mwAbsolute_adapted` evaluates the formula at one for both extended characters
and for the pairing, using the unramified choices and even valuation test on
the root contributions. `mwAbsolute_transport` uses common dual and root
data and unchanged character values. It applies the pinning calculation to
show that the scalar changes by the restricted torus character. Neither
lemma asserts that the chosen coordinates exist for every diagram or that
the pairing is trivial for arbitrary cycles. In particular the unramified
pairing assertion on p. 164 and the comparison across different tori need
additional input.
