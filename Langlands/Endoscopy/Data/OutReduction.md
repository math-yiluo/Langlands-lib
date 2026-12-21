# Reduction of the kernel of Aut(G') → Out(G') to a centralizer statement

This module works with an endoscopic datum `D` for a twisted matrix L-group `L`, as defined in
`Langlands.Endoscopy.Data.Out`. There $\hat G$ is `L.dual`, $\hat G'$ is `D.dual`, $\tilde s$ is
`D.s`, and $Z(\hat G)$ is `center L.toMatrixLGroup`. The group `D.aut` consists of the elements
$x \in \hat G$ that normalize $\hat G'$ and satisfy $x \tilde s x^{-1} = z \tilde s$ for some
$z \in Z(\hat G)$. The subgroup `D.outKernel` consists of the elements of `D.aut` that act on
$\hat G'$ by an inner automorphism, that is, $x y x^{-1} = k y k^{-1}$ for all $y \in \hat G'$ and
some fixed $k \in \hat G'$.

## The easy inclusion

`center_inf_aut_le_outKernel`: an element $z$ of $Z(\hat G) \cap \mathrm{Aut}(\hat G')$
commutes with every element of $\hat G' \subseteq \hat G$. So it acts on $\hat G'$ as the identity,
which is the inner automorphism given by $k = 1$.

`dual_sup_le_outKernel` combines this with `D.dual_le_outKernel` from the Library. It gives
$\hat G' \sqcup (Z(\hat G) \cap \texttt{D.aut}) \le$ `D.outKernel`, the join being taken in the
lattice of subgroups.

## The reduction

`outKernel_eq_of_centralizer` proves the equality
$$\texttt{D.outKernel} = \hat G' \sqcup (Z(\hat G) \cap \texttt{D.aut})$$
under the following hypothesis. Every $c \in \hat G$ that commutes with all of $\hat G'$ and
satisfies $c \tilde s c^{-1} = z \tilde s$ for some $z \in Z(\hat G)$ can be written as $g \cdot w$
with $g \in \hat G'$ and $w = g^{-1} c \in Z(\hat G)$.

Proof. Let $x$ be in the kernel, acting on $\hat G'$ like $k \in \hat G'$. Then $c = k^{-1} x$
lies in `D.aut`, because $\hat G' \subseteq$ `D.aut`. It centralizes $\hat G'$, since
$k^{-1} x y = k^{-1}(x y x^{-1}) x = k^{-1}(k y k^{-1}) x = y k^{-1} x$. The hypothesis gives
$g \in \hat G'$ with $g^{-1} c$ central. The element $g^{-1} c$ also lies in `D.aut`. Hence
$x = (k g)(g^{-1} k^{-1} x)$ lies in $\hat G' \sqcup (Z(\hat G) \cap \texttt{D.aut})$.

This is the first step of the argument of Kottwitz and Shelstad, *Foundations of twisted
endoscopy*, Astérisque 255 (1999), §2.1, pp. 18–19. The module `Langlands.Endoscopy.Data.OutProof`
verifies the hypothesis for reductive matrix models.
