# The kernel of `Aut(G') → Out(G')`

This module adds a reductivity hypothesis on matrix models of the L-group,
proves the general inclusions of $\hat G'$ in $\mathrm{Aut}(G')$ and in the
kernel of $\mathrm{Aut}(G')\to\mathrm{Out}(G')$, and states the
determination of that kernel by Kottwitz and Shelstad. It builds on
`Langlands.Endoscopy.Data.Basic`, whose `EndoscopicDatum.aut`,
`EndoscopicDatum.outKernel` and `EndoscopicDatum.Out` it uses.

Sources:

- R. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*,
  Astérisque 255, 1999, §2.1, pp. 18–19: the homomorphism (2.1.8), its
  kernel $K=\hat H C$, and the exact sequence
  $1\to \mathcal Z^\Gamma\to \mathrm{Aut}(H,\mathcal H,s,\xi)/\hat H\to
  \mathrm{Out}(H,\mathcal H,s,\xi)\to 1$ with
  $\mathcal Z=Z(\hat G)/(Z(\hat G)\cap\hat H)$.
- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, Progress in Mathematics 316, 2016, I.1.5, p. 9: the same
  exact sequence
  $1\to (Z(\hat G)/(Z(\hat G)\cap\hat G'))^{\Gamma_F}\to
  \mathrm{Aut}(\mathbf G')/\hat G'\to\mathrm{Out}(\mathbf G')\to 1$,
  quoted from Kottwitz–Shelstad.

## Reductive matrix models

`MatrixLGroup.IsReductiveModel L` says that the dual group
$\hat G=$ `L.dual` is Zariski closed in $\mathrm{GL}_n(\mathbb C)$
(`MatrixLGroup.Algebraic`, from `Langlands.Endoscopy.Generic.Semisimple`)
and stable under conjugate transpose. A Zariski closed subgroup of
$\mathrm{GL}_n(\mathbb C)$ stable under conjugate transpose is reductive:
the orthogonal complement of an invariant subspace is invariant, so every
representation in $\mathbb C^n$ is completely reducible. Conversely every
complex reductive group has a faithful representation with self-adjoint
image (the complexification of a unitary representation of a maximal
compact subgroup). Connectedness of $\hat G$ is already a field of
`MatrixLGroup`; for a Zariski closed subgroup, connectedness in the
analytic topology implies Zariski connectedness. So `IsReductiveModel L`
says that $\hat G$ is a connected complex reductive group in a faithful
matrix realization. The hypothesis constrains only $\hat G$, not the
action of $W$ or the twist.

## Proved inclusions

For every endoscopic datum `D` (twisted or standard):

- `EndoscopicDatum.mem_dual_iff`: $g\in\hat G'$ (`D.dual`) iff $g$ lies in
  the identity component of the centralizer of $\tilde s$ in $\hat G$; this
  rewrites the field `dual_eq`.
- `dual_le`, `commute_s_of_mem_dual`: $\hat G'\subseteq\hat G$, and the
  elements of $\hat G'$ commute with $\tilde s$.
- `dual_le_aut`: $\hat G'\subseteq\mathrm{Aut}(G')$. An element $g$ of
  $\hat G'$ normalizes $\mathcal G'$ because $(g,1)\in\mathcal G'$, and
  $g\tilde s g^{-1}=\tilde s$.
- `dual_le_outKernel`: $\hat G'$ lies in the kernel `D.outKernel` of
  $\mathrm{Aut}(G')\to\mathrm{Out}(G')$, since $g\in\hat G'$ acts on
  $\hat G'$ by the inner automorphism of $g$.
- `dual_normal`: $\hat G'$ is normal in $\mathrm{Aut}(G')$ (elements of
  $\mathrm{Aut}(G')$ normalize $\hat G'$ by `conj_mem_dual`), and
  `AutModDual D` is the quotient group $\mathrm{Aut}(G')/\hat G'$, the
  middle term of the exact sequence.
- `card_out_eq_of_outKernel_eq`: if the kernel equals $\hat G'$ then
  $|\mathrm{Out}(G')|=|\mathrm{Aut}(G')/\hat G'|$ (`Nat.card`, so both sides
  are $0$ when infinite).

## Statements

`OutKernelStatement` is Kottwitz–Shelstad's determination of the kernel: for
every twisted matrix model `L` whose underlying matrix model is reductive,
every cocycle `a` and every endoscopic datum `D` for `(L, a)`,
$$\mathrm{outKernel}(D)=\hat G'\cdot\bigl(Z(\hat G)\cap\mathrm{Aut}(G')\bigr),$$
written `D.outKernel = D.dual ⊔ (center L.toMatrixLGroup ⊓ D.aut)`. Here
$\hat G'$ is normal in $\mathrm{Aut}(G')$, so the subgroup join is the
product set. In Kottwitz–Shelstad the group $C$ is the set of
$z\in Z(\hat G)$ whose image in $Z(\hat G)/(Z(\hat G)\cap\hat H)$ is fixed
by $\Gamma$; such $z$ are exactly the central elements normalizing
$\mathcal H$ (for $(h,w)\in\mathcal H$, $z(h,w)z^{-1}=(z\,w(z)^{-1}h,w)$), and
condition (2.1.6) holds for every central $z$, so $C=Z(\hat G)\cap
\mathrm{Aut}(G')$. Together with the definitional surjection of
$\mathrm{Aut}(G')$ onto `Out`, the statement gives the exact sequence of
Mœglin–Waldspurger I.1.5 at its middle term.

The proof of Kottwitz–Shelstad modifies a kernel element by $\hat H$ to
centralize $\hat H$, uses a $\tilde s$-stable Borel pair $(\hat B,\hat T)$
(available because $\tilde s$ is semisimple) to see that the centralizer of
$(\hat T^{\theta})^0\subseteq\hat H$ is $\hat T$, and concludes with the
connectedness of $(\hat T/Z(\hat G))^\theta$. The reductivity hypothesis is
what makes these structure facts available in the matrix model.

`StandardOutKernelStatement` is the standard case: for a reductive matrix
model `L` and a standard endoscopic datum `D` (`twist = 1`, `a = 1`), the
kernel is $\hat G'$. Here $Z(\hat G)$ lies in every maximal torus, hence in
$\hat G'=Z_{\hat G}(s)^0$, which contains a maximal torus of $\hat G$. With
`card_out_eq_of_outKernel_eq` it gives
$|\mathrm{Out}(G')|=|\mathrm{Aut}(G')/\hat G'|$. The number
$|\mathrm{Out}(G')|$ is the cardinality $\lambda$ of
$\mathrm{Aut}(H,s,\eta)/H_{\mathrm{ad}}(F)$ in Kottwitz's formula
$\iota(G,H)=\tau_1(G)\tau_1(H)^{-1}\lambda^{-1}$ for elliptic $H$
(R. Kottwitz, *Stable trace formula: elliptic singular terms*, Math.
Ann. 275 (1986), §9.4).

This file states the two theorems and does not prove them.
