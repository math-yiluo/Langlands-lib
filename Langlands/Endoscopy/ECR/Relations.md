# Endoscopic character relations for fixed packets

In `Langlands.Endoscopy.ECR` take the local data of `Split` and the
normalized occurrence sum $D_\psi$ of `Distribution`. The propositions
specify what the classification must supply for each choice of inputs.
They do not assert the existence of packets, transfer or character evaluations.

## Principal comparison

`Principal S P` supplies tests on $\mathrm{GL}_N(E)\rtimes\theta$, the
single twisted coset, with the distribution character of the Whittaker
extension $\widetilde\pi_\psi$. Its `matching` is the matching of orbital
integrals relative to the specified principal embedding. `ECR1Statement`
requires, for all such matching tests,

$$\Theta_{\widetilde\pi_\psi}(\widetilde f)=D_\psi(0,f_G),
\qquad f_G\in C_c^\infty(G^\circ).$$

Even for an orthogonal packet the right side uses full group characters
evaluated on the zero extension and the full group index.

## Endoscopic comparison

Fix $s\in A_\psi$ and `D : Endoscopic S P s`. The data include the
split, the ordered pair of characters and the two paired packets at the
**twisted** parameters $Q_\pm=\psi_\pm\otimes\eta_\pm$.
`Transfer.induced` specifies which embedding
$\xi:{}^L(G_+^\circ\times G_-^\circ)\hookrightarrow{}^LG^\circ$
the character pair determines. `D.induced` requires this relation for
`D.xi`. `D.Matches f h` uses that very embedding for matching orbital
integrals of $f$ and $h_+\otimes h_-$. Both matching predicates are
inputs, to be instantiated with Arthur's Whittaker normalization as in
Remark 1.6.1, with the pinned data and compatible measures. The formulas
do not imply that changing the characters preserves matching.

`ECR2Statement` quantifies over all full tests $f$ satisfying
`Spectrum.Support P s f` and all matching pairs of connected tests $h$.
It requires

$$\underbrace{D_{Q_+}(0,h_+)\,D_{Q_-}(0,h_-)}_{\texttt{D.value h}}
  = D_\psi(s,f).$$

Each factor has its own index $[G_\pm:G_\pm^\circ]^{-1}$ and pairing at
$s_{Q_\pm}$. The right side has $[G:G^\circ]^{-1}$ and pairing at
$s+s_\psi$. The construction uses the chosen packets directly. An application
to a classification uses its assigned packets throughout, including when
parameters agree.

`IndependenceStatement D` compares `D.value` at any two pairs matching
the same allowed $f$ with all of `D` fixed. `IndependenceOfECR2Statement`
is the separate, universally quantified implication from `ECR2Statement`
to this independence. Its mathematical origin is equality of the two
products to the same right side. It assumes neither ECR1 nor existence of
a matching pair. This file states these propositions without proving them.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.1–1.2 pp. 16–17, §1.4 p. 18, §1.6 pp. 21–22 (ECR1), (ECR2) and Remark 1.6.1.
