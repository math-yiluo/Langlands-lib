# Proof of the existence of the canonical extension of the kernel character

This module proves `Langlands.Endoscopy.Global.Realization.Auxiliary.Central.CanonicalExtensionStatement`
as the theorem
`Langlands.Endoscopy.Global.Realization.Auxiliary.Central.canonicalExtensionStatement`. The
statement is in `Langlands.Endoscopy.Global.KernelCharacter`.

## The statement

Let `A` be auxiliary data for a realization of an endoscopic datum: a central extension
$\tilde G' \to G'$ with kernel $\tilde C'$ (`A.Kernel`), and an embedding
$\tilde\xi' : \mathcal G' \to {}^L\tilde G'$ (`A.embedding`). Let $Z$ be a central induced torus of
the K-group, with inverse image $\tilde Z'$ (`C.torus.Z`) in $\tilde G'$, inclusion
$i : \tilde C' \to \tilde Z'$ (`C.inject`) and projection $p : \tilde Z' \to Z$ (`C.project`).
Let `pair` be a torus correspondence (`IsGlobalTorusCorrespondence`). Let
$P : {}^L\tilde G' \to \hat{\tilde C}'$, $P_{\tilde Z} : {}^L\tilde G' \to \hat{\tilde Z}'$ and
$P_Z : {}^LG \to \hat Z$ be natural extensions of the maps dual to the inclusions
(`CentralDualProjection`). Assume that $P_{\tilde Z}$ restricts to $P$ along $i$
(`IsKernelCompatible`) and that $P_Z$ is dual on $\hat G'$ to the embedding $Z \to G'$
(`IsDualCompatible`). Then there is an automorphic character $\chi$ of $\tilde Z'$ that is the
canonical extension for $P_{\tilde Z}$ and $P_Z$ (`IsCanonicalExtension`). Moreover, for every
canonical character $\chi_0$ of $\tilde C'$ attached to $P$ (`IsCanonicalCharacter`),
$\chi \circ i = \chi_0$ on the adelic points of $\tilde C'$.

This is the existence of the character $\tilde\lambda'$ on $\tilde Z'(\mathbb A)/\tilde Z'(F)$ in
Arthur, *A stable trace formula I. General expansions*, p. 58, the page cited in the statement
module.
Its local analogue is Langlands and Shelstad, *On the definition of transfer factors*, Math. Ann.
278 (1987), (4.4).

## Auxiliary results

All are in the namespace `Langlands.Endoscopy.Global.CanonicalExtension`.

- `dualAct_one_left`, `dualAct_one_right`, `dualAct_mul`, `dualAct_inv`: the action `dualAct` of
  `W` on a dual torus is an action by group automorphisms.
- `dualAct_comp`: this action commutes with pulling back along the cocharacter map of a
  homomorphism of tori. The proof uses `cocharacterLattice.galoisRepresentation_postcompose`.
- `kernel_comp_map_eq_one`: for a central extension `E`, the kernel embedding followed by
  `E.map i` is trivial. The kernel is the range of `kernelι (E.map i)` (`E.quotient`,
  `E.kernel_eq`), and `mem_range_kernelι_iff` gives the claim.
- `inject_comp_project`: $p \circ i = 0$. Since `C.embed : Z → G'` is a closed immersion, it is a
  monomorphism. So it suffices to check $\mathrm{embed} \circ p \circ i = 1$ on points. The
  pullback square `C.preimage` gives $\mathrm{embed} \circ p = \mathrm{projection} \circ
  \mathrm{embed}_{\tilde Z'}$, and `C.inject_embed` together with `kernel_comp_map_eq_one`
  finishes the proof.
- `comp_project_comp_inject`: for every $t \in \hat Z$, the pullback of $t$ along
  $X_*(p) \circ X_*(i)$ is trivial. This follows from `inject_comp_project`.
- `torus_factor_comp`: let $a$ and $b$ be maximal tori of $\tilde G'$ and $G'$, and let
  $f_{ab} : a \to b$ cover the projection $\tilde G' \to G'$. If $k_t : \tilde Z' \to a$ and
  $k : Z \to b$ factor the inclusions, then $f_{ab} \circ k_t = k \circ p$. It is checked on
  points after composing with the monomorphism $b \to G'$.

## The proof of `canonicalExtensionStatement`

**The map $f$.** On $\mathcal G'$, define
$$f(x) = P_{\tilde Z}(\tilde\xi'(x)) \cdot \big(P_Z(x) \circ X_*(p)\big)^{-1} \in \hat{\tilde Z}'.$$
The cocycle properties of $P_{\tilde Z}$ and $P_Z$, `embeddingPoint_mul` and the lemmas on
`dualAct` show that $f$ is a 1-cocycle for the action of $\mathcal G'$ through $\mathcal G' \to W$.
The continuity of $P_{\tilde Z}$, $P_Z$ and $\tilde\xi'$ shows that $x \mapsto f(x)(y)$ is
continuous for every cocharacter $y$ of $\tilde Z'$.

**$f$ is trivial on the dual torus of a maximal torus of $G'$.** The field `A.dual` gives maximal
tori $a$ of $\tilde G'$ and $b$ of $G'$, and a map $f_{ab} : a \to b$ covering the projection.
On the dual torus of $b$, $\tilde\xi'$ is given by the dual pullback along $f_{ab}$. The groups
$\tilde G'$ and $G'$ are reductive, so the central tori $\tilde Z'$ and $Z$ factor through $a$ and
$b$ (`relativeMaximalTorusCentralFactor_comp`, module
`Langlands.GroupScheme.Torus.MaximalSelfCentralizingDescent`). Call the factorizations $k_t$ and
$k$. Let $z$ be a point of the dual torus of $b$. The field `torus` of $P_{\tilde Z}$ gives
$P_{\tilde Z}(\tilde\xi'(z)) = z \circ X_*(f_{ab} \circ k_t)$. The hypothesis `IsDualCompatible`
gives $P_Z(z) \circ X_*(p) = z \circ X_*(k \circ p)$. These are equal by `torus_factor_comp`, so
$f(z) = 1$.

**$f$ is trivial on $\hat G'$.** By the cocycle identity, for each cocharacter $y$ of $\tilde Z'$
the map $\varphi_y : g \mapsto f(g, 1)(y)$ is a continuous character of $\hat G'$. The group
$\hat G'$ is connected (`R.connected`) and polynomially defined (`isPolynomiallyDefined_dual`,
module `Langlands.Endoscopy.Data.OutProof`). The dual torus $\hat T$ of $b$ lies in $\hat G'$,
is diagonalized by one matrix, and is its own centralizer in $\hat G'$ (the fields of
`R.dualModel.isDual b`). So $\varphi_y$ is trivial on the centralizer of $\hat T$ by the previous
step. Then `Langlands.Group.MatrixGroupCharacter.eq_one_of_trivial_on_centralizer` (module
`Langlands.Group.MatrixGroupCharacter`) gives $\varphi_y = 1$. Hence $f(x) = 1$ whenever $x$ lies
over $1 \in W$, since then the first coordinate of $x$ lies in $\hat G'$ (`R.dual_eq`).

**The parameter $c$.** Let $s$ be the section of $\mathcal G' \to W$ from `D.datum.split`, and
put $c(w) = f(s(w))$. Write $x = u \cdot (u^{-1} x)$ with $u = s(w)$, where $w$ is the image of
$x$. The cocycle identity and the previous step give $f(x) = c(w)$. So
`Setting.Datum.isContinuousDualCocycle_of_factors` makes $c$ a continuous dual cocycle. By the
definition of $f$, $c$ satisfies `IsExtensionParameter`. Then
$\chi = \mathrm{pair}(\tilde Z', c)$ is automorphic (`automorphic` field of the torus
correspondence) and is a canonical extension.

**Restriction to $\tilde C'$.** Let $\chi_0$ be canonical for $P$ with parameter $c_0$. By
`IsKernelCompatible`, $P(\tilde\xi'(x)) = P_{\tilde Z}(\tilde\xi'(x)) \circ X_*(i)$. This equals
$c(w) \circ X_*(i)$ times the pullback of $P_Z(x)$ along $X_*(p) \circ X_*(i)$, and the second
factor is trivial by `comp_project_comp_inject`. So $w \mapsto c(w) \circ X_*(i)$ is a kernel
parameter for $P$. By `IsKernelParameter.unique` it equals $c_0$. The `natural` field of the torus
correspondence, applied to $i$, then gives $\chi_0(y) = \chi(i(y))$.
The kernel and inverse image are induced tori. These two torus witnesses
justify naturality, and the second also justifies automorphy above.

The main theorem sets `maxHeartbeats` to 1000000 because elaborating the proof exceeds the default
budget.
