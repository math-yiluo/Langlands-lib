# Translate estimates on the normalized automorphic action

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1204–1206, select the discrete terms using an infinitesimal
character and an outside Hecke character. On p. 1206 the further twist by
$\lambda$ sends the latter character to $c^V\otimes\lambda$. The following
transfer principle is a derived analytic result for the character used to
normalize the action **before** that Fourier twist. It also applies to any
continuous unitary character trivial on $G(\mathbb A_F)^1$.

Let $\rho$ be `canonicalL2RightAction` for a smooth connected reductive group
over a number field and let $\chi$ be such a character. Let $L_p$ be compact
open subgroups and $V$ a finite set of finite places. Assume that the outside
subgroup $K$ is compact. Its elements have infinite and retained coordinates
equal to one and coordinates in $L_p$ elsewhere. Take the integrable test
$$
 f(g)=1_{\{\forall p\notin V,\ g_p\in L_p\}}\,
 f_\infty(g_\infty)\prod_{p\in V}f_p(g_p)
$$
with smooth compactly supported $f_\infty$ and Schwartz–Bruhat $f_p$.
Use `Measure.haar` on $G(\mathbb A_F)$, with the indicator as displayed.

`CharacterTranslateStatement` assumes the Library proposition
`LevelSelectedTranslateEstimateStatement` for the canonical action. It
concludes `SelectedTrace.HasTranslateEstimate` for $f$ and the action
$g\mapsto\chi(g)\rho(g)$ on the selected closed subspace for **that action**,
at arbitrary $\nu$ and away data $c$, with the same $K$ and `awayPoints`.
In particular the approximants have finite-dimensional translate spaces of
dimension at most $B(n+1)^e$ and $L^1$ errors at most $C/(n+1)^{e+2}$.
The selected span itself can be infinite-dimensional. The analytic estimate
for $\rho$ remains a premise.

The normalization of this implication is fixed by transferring to the
canonical labels $\nu\circ\mathrm{centerShift}(-d\chi)$ and
$g\mapsto\chi(g)^{-1}c(g)$ and to the test $\chi f$. There is no central
determinant or external Fourier phase in this transfer.
