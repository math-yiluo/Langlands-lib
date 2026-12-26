# Self-dual Cartan measures under a change of Fourier pairing

The module `Langlands.Endoscopy.LieKernel.ChangeMeasures` proves the measure
assertion of `KernelChangeStatement` (module `Langlands.Endoscopy.LieKernel.Change`)
for the Cartan subspaces: if $\tau$ relates the Fourier pairings $(\psi,B)$ of a
kernel $P$ and $(\psi',B')$ of a kernel $Q$, i.e.
$\psi'(B'(v,w))=\psi(B(v,\tau w))$, and both self-dual Cartan measures at $x$ are
Haar measures, then
$$
dZ'_x=|\det(\tau|_{\mathfrak t_x})|_F^{1/2}\,dZ_x
$$
(`ChangeMeasures.dZ_change`). Here `Kernel.dZ x` is the self-dual measure
(`selfDualMeasure`) of the character pairing of the restriction of the form to the
Cartan subspace $\mathfrak t_x$ (`ChangeMeasures.cartanForm`, `ChangeMeasures.dZ_eq`),
and $\tau|_{\mathfrak t_x}$ is `ChangeCartan.restrictEquiv`.

## Reduction to the abstract change of self-dual measures

The general rule is `SelfDualChangeStatement` (module
`Langlands.Endoscopy.LieKernel.Fourier`), taken as the hypothesis `hSD`: for
symmetric nondegenerate forms $B,B'$ on a finite-dimensional space related by an
automorphism $\sigma$ through $\psi'(B'(v,w))=\psi(B(v,\sigma w))$, the self-dual
measure of $B'$ is $|\det\sigma|_F^{1/2}$ times that of $B$. `dZ_change` applies it on
$V=\mathfrak t_x$ with its module topology (`isModuleTopology_cartan`), the restricted
forms, and $\sigma=\tau|_{\mathfrak t_x}$; the relation restricts from
$\mathfrak g$, and $\tau$ preserves $\mathfrak t_x$ because it commutes with brackets
(`ChangeCartan.map_lie`). It remains to check the hypotheses on the restricted forms.
Symmetry is inherited (`cartanForm_isSymm`). Nondegeneracy is the next point.

## Nondegeneracy from the self-dual measure

`ChangeMeasures.cartanForm_nondegenerate`. If `P.dZ x` is an additive Haar measure,
it is nonzero (it gives the whole space positive measure), so by
`ChangeMeasures.nondegenerate_of_selfDualMeasure_ne_zero` the restricted form is
nondegenerate.

`nondegenerate_of_selfDualMeasure_ne_zero`. Let $B$ be a symmetric form on a
finite-dimensional space $V$ over a nonarchimedean local field whose self-dual measure
is nonzero. By the definition of `selfDualMeasure` there is then a Haar measure $m$
with Fourier inversion $\mathcal F\mathcal F\varphi=\varphi(-\,\cdot)$ for every
Schwartz–Bruhat function $\varphi$. Suppose $B(r,\cdot)=0$ with $r\ne0$. Then the
transform $\mathcal F\varphi$ is invariant under translation by $r$
(`bicharacterFourier_add`), hence so is $\mathcal F\mathcal F\varphi$, and inversion
gives $\varphi(-r)=\varphi(0)$ for every Schwartz–Bruhat $\varphi$. Taking for
$\varphi$ the indicator of a compact open subgroup not containing $-r$ (which exists
by `CompactOpenExhaustion.exists_subset`) gives $0=1$. So $B$ is separating on the
left, and by symmetry on the right.
