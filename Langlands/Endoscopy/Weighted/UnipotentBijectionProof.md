# Proof of the change of variables for triangular maps

`unipotentBijection` proves
[`UnipotentBijectionStatement`](UnipotentBijection.md): a measurable map
$\Phi$ of a finite-dimensional space $V$ over a nonarchimedean local field
$F$ that is triangular with injective linear part $A$ along a filtration
$V=W_0\supseteq\cdots\supseteq W_r=0$ is bijective and satisfies
$\Phi_*\mu=|\det A|_F^{-1}\mu$ for every additive Haar measure $\mu$.

## Unipotent triangular maps

Call $\Psi:V\to V$ *unipotent triangular* if
$\Psi(y+w)-\Psi(y)-w\in W_{i+1}$ for all $i$, $y\in V$ and $w\in W_i$.

- `injective_of_triangular`: if $\Psi(y)=\Psi(y')$, then $y'-y\in W_i$ for
  every $i$, by induction on $i$. If $w=y'-y\in W_i$, the condition gives
  $-w\in W_{i+1}$. For $i=r$ this gives $y=y'$.
- `surjective_of_triangular`: for a target $v$, induction on $i$ gives $y$
  with $v-\Psi(y)\in W_i$. If $e=v-\Psi(y)\in W_i$, then
  $v-\Psi(y+e)=-(\Psi(y+e)-\Psi(y)-e)\in W_{i+1}$. For $i=r$ this gives
  $v=\Psi(y)$.
- `measurePreserving_of_triangular`: if moreover $\Psi$ is measurable and
  $W$ is decreasing, $\Psi$ preserves every additive Haar measure $\mu$ on
  $V$. The proof is by induction on $r$, for all spaces $V$ at once.
  - For $r=0$, $V=W_0=W_r=0$, and $\Psi$ is the identity.
  - For $r+1$, choose a complement $C$ of $W_1$
    (`Submodule.exists_isCompl`). Let $e:C\times W_1\to V$,
    $(c,w)\mapsto c+w$, be the linear isomorphism
    (`Submodule.prodEquivOfIsCompl`), and let $p_C$, $p_W$ be the two
    projections. The triangularity condition for $i=0$, $y=0$ shows that
    $\Psi(c+w)\equiv\Psi(0)+c \pmod{W_1}$. So in these coordinates
    $$
    e^{-1}\Psi e(c,w)=(c_0+c,\ g_c(w)),\qquad c_0=p_C\Psi(0),\quad
    g_c(w)=p_W\Psi(c+w).
    $$
    Each $g_c$ is a measurable unipotent triangular map of $W_1$ for the
    filtration $W'_i=W_{i+1}\cap W_1$, which has length $r$. Indeed, for
    $w\in W_{i+1}$ the element
    $D=\Psi(c+y+w)-\Psi(c+y)-w$ lies in $W_{i+2}\subseteq W_1$, so
    $g_c(y+w)-g_c(y)-w=p_W(D)=D$. By the induction hypothesis each $g_c$
    preserves the Haar measure $\mu_W$ of $W_1$ (`Measure.addHaar`), and
    translation by $c_0$ preserves the Haar measure $\mu_C$ of $C$.
    Fubini's theorem in the form `MeasurePreserving.skew_product` shows that
    $e^{-1}\Psi e$ preserves $\nu=\mu_C\otimes\mu_W$. Finally
    $e_*\nu=c\,\mu$ for some $c>0$
    (`Langlands.HarmonicAnalysis.exists_map_eq_smul`). Hence
    $c\,\Psi_*\mu=\Psi_*e_*\nu=e_*\nu=c\,\mu$, and $\Psi_*\mu=\mu$.

  The subspaces $C$ and $W_1$ carry the subspace topology. This is their
  module topology (`Langlands.HarmonicAnalysis.isModuleTopology_submodule`).
  They are locally compact and second countable
  (`locallyCompactSpace_of_finiteDimensional`,
  `secondCountableTopology_of_finiteDimensional`).

## The general case

Since $V$ is finite-dimensional and $A$ is injective, $A$ is a linear
automorphism $T$ (`LinearEquiv.ofInjectiveEndo`). Its restriction to each
$W_i$ is injective, hence surjective, so $T^{-1}(W_i)\subseteq W_i$. Then
$\Psi=T^{-1}\circ\Phi$ is unipotent triangular, since
$\Psi(y+w)-\Psi(y)-w=T^{-1}(\Phi(y+w)-\Phi(y)-Aw)$. It is also measurable.
Hence $\Phi=T\circ\Psi$ is bijective, and
$$
\Phi_*\mu=T_*\Psi_*\mu=T_*\mu=|\det T|_F^{-1}\mu
$$
by `Langlands.HarmonicAnalysis.map_linearEquiv_addHaar`. Here $|\cdot|_F$ is
Mathlib's modulus `MeasureTheory.distribHaarChar F`. It agrees with
`LocalField.residueNormalizedAbsoluteValue F` by
`Langlands.HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue`,
and $\det T=\det A$.
