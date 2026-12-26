# Induced spectral blocks and finite compact types

`RhoBlocksStatement` is a conditional form of (7)–(8) in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.5.7, printed
pp. 1077–1078 (PDF pp. 517–518).

## The induced subspace

In (7) the subspace $B_{i,l}$ of the tempered distribution space $D$ is
obtained by induction from an elliptic space with fixed infinitesimal
parameter and a fixed relative twist. One can take $i$ to be a Weyl orbit of
pairs (inducing Levi, infinitesimal parameter), and $l$ to record the choice
of pair within the orbit and the relative twist. The dual measure factor is
included in the distributions. Work on the imaginary axis $E$, with the
parameter $2\pi i\langle t,\cdot\rangle$, and let $U$ be a subspace of
coefficient functions there.

Write $F$ for the injective map taking a tensor to its Fourier height
integrals on constant terms and $\rho:D\to U\otimes D$ for the linear
coefficient map of the lemma. Assume each $B_{i,l}$ is spanned by elements
$d$ with the following property. For some $u\in U$ depending on $d$, the
element $d$ lies in the span of constituents $p$ satisfying
$$
F(\rho p)=F(u\otimes p).
$$
This states explicitly a sufficient compatibility of the construction on
representations with the inducing data. The constituents for one generator
must share a coefficient, but need not belong to the block. We do not prove
this representation-theoretic input. Linearity and injectivity give
$\rho d=u\otimes d$ for each such generator, hence $\rho(B_{i,l})$ lies in
the image of $U\otimes B_{i,l}\to U\otimes D$.

## Uniform support under height cutoffs

Let $R:G\to M$ be the constant term on compact tests and $\Theta:G\to A$
rational theta with values in almost compact invariant tests. Write $I(d,m)$
for the Schwartz function of central twists on a compact Levi test. Assume
that $F(u\otimes d)(g,X)$ is the height coefficient of $u I(d,Rg)$, and that
the height coefficient of $I(d,\operatorname{cut}_b(\Theta g))$ equals
$b(X)F(\rho d)(g,X)$. This last hypothesis combines the lemma's integral
formula with the action of a height cutoff.

`OnSpectralTypes` means that the evaluations vanish for all blocks outside
a finite set of labels, at every twist. A support bound for $Rg$ then holds
for **every** cutoff of $\Theta g$ with the same labels. Indeed the tensor
image statement gives vanishing of the height coefficients outside the set,
and Fourier inversion gives vanishing at every central twist.

For the implication (8), `finG` and `finA` model the subspaces of tests finite
under left and right compact group actions. We assume the two directions of
the support criteria used here. Each input in `finG` has a constant term with
a finite support bound, and one uniform bound for all cutoffs puts an output
in `finA`. Identifying these criteria with Paley–Wiener support via the
symmetrized elliptic spectra is external to this statement.
