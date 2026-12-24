# Prime comparison at an aligned quasi-split choice

`AlignedComparisonStatement` combines the root model, the relative position
of torus embeddings and the classical four-term factor. It is a conditional
torus version of Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, (4.3.1)–(4.3.3), Proposition 4.5.1 and Remark 4.5.2,
pp. 63, 65–68.

## Classical and root data

Use the inverse datum $D'$ and a quasi-split choice $c$ for the related
pair over a nonarchimedean local field, with the Weil transfer data in
`TransferFactor.Weil.IsQuasiSplitTransferData`. Require strong regularity on
$G$, an isomorphism of the tori, and alignment of the torus point $t$ with
$\gamma_G$ itself. The difference roots must take values distinct from one
at $t$. The classical value $\Delta$ is `pinnedWithoutIV` for $D'$.

The statement gives $j(s_T)=s^{-1}$ and $\Delta_{III_1}=1$. It exhibits a
classical third cocycle $a$ whose pairing at $t$ gives $\Delta_{III_2}$, a
signed root extension $E$, an algebraic χ-character $\theta$ and the
pinning function normalized by $\Delta_I$. It also gives matrices
$c_H=j(a)c_G$ with χ-coordinates. For each set of these coordinates write
$r_G,r_H$ for the two χ-cochains and $m_G,m_H$ for the Tits representatives.

## Inputs for the cover calculation

* Use labels with $t_R/t_X=t_G/t_H$, a root parameter $r$ with character
  coordinates $r_G/r_H$ and a split correction $u_0$ for $t_X$. On each
  root tuple lift, assume that the square of the orbit product of the
  χ-data equals the ordinary torus pairing of $(r_G/r_H)^2$ at its image.
* Use two covered torus maps over the Weil group, sharing the topologically
  embedded analytic dual torus with matrix coordinate $j$. Their sections
  have matrices $m_Gs_0$ and $j(u_0^{-1})m_Hs_H$.
* The ordinary correspondence on the common torus must agree with the
  classical pairing on analytic cocycles. Assume bounded cochain lifting.
  For an auxiliary extension $P:S_1\to S$ use `TorusComparisonAt` with
  correction $u'$, kernel character $\lambda$ and correspondence $J$,
  continuity of $P$, naturality and the analogous ordinary and lifting
  hypotheses on $S_1$.

The general results used as premises are the fibre, matrix position,
parameter fibre, character square and torus cover statements and their
indicated inputs. No identification of $E$ with a pushout and no
cohomology comparison between $a$ and the covered position are assumed.

## Conclusion on the fibre

`ComparesAtPosition` applies to double pushouts $R,X$ representing the two
labels. The root character $\chi$, the relative character $I$ common to
all torus conjugates of the given maps, the split comparing character
$\mu$ and the auxiliary comparing character $\mu_1$ are unique for the
specified parameters. There is a unique algebraic identification $e:R\to E$
over the base preserving the signs with $\chi=\theta\circ e$.

The cover value $d_X$ is `primeOnTorus` with $I$, the pinning function
transported by $e$ and scalar one. It satisfies `IsPrimeOnTorus`. Put
$\nu=J(u'/f^*u_0)$. The central restriction is $\nu|_{\ker P}=\lambda^{-1}$,
and $\mu_1(x,y)=\mu(x)\nu(y)$ throughout the pullback. On the fibre over $t$,
$$
  \Delta=d_X(x)\mu(x),\qquad
  \Delta\nu(y)=d_X(x)\mu_1(x,y).
$$
Thus changing the cover lift cancels in the product and translating $y$ by
an element of the kernel multiplies both auxiliary values by its inverse
$\lambda$-value. This comparison concerns one aligned choice in the split
classical presentation. It does not assert existence of the stipulated
covered maps, independence of the classical choice, or descent from all
torus calculations to the full endoscopic group.
