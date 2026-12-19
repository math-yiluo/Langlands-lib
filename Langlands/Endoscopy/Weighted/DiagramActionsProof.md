# Equivariance of the two summands of the centralizer diagram

`Langlands.Endoscopy.Weighted.diagramActions` proves
[`DiagramActionsStatement`](DiagramActions.md) for all universe levels of the field
and of the acting group. The statement page names the sources: Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.3, and *L'endoscopie tordue n'est
pas si tordue, intégrales orbitales*, §3.5–§3.6, and summarizes the argument:
matched reflections agree, so the discrepancy between the two based actions is a
Weyl element fixing a base, and Weyl elements act trivially on centres. The Lean
proof carries this out using only the lattice data recorded in `DiagramTorusMaps`,
`DiagramRootTable`, `DiagramAmbient` and `DiagramTransport`. In particular the
coroot image and the comparison of Cartan integers, which are also part of
`DiagramRootScaleStatement`, are derived here directly from the fields of the root
table. The hypothesis `DiagramSemisimple B` is not used.

Notation: $m$ is `P.matchRoot`, $\mu_i$ is `P.multiplier i`
$=$ `normFactor`$\cdot d_i$, $F=\pi\circ f\circ e_2:Y_B\to Y_{D'}$, and $\eta$ is the
identification `C.h` of the cocharacter lattices of $H$ and $E$. An
automorphism $x$ acts on cocharacters on the left by `x.coweightEquiv.symm`, written
$x\cdot y$; on indices it acts by `x.indexEquiv`.

## Coroot images and Cartan integers

1. `π_twist`, `π_norm`. Since $y-\theta y$ lies in the kernel of $\pi$ (the
   `kernel` field of `DiagramTorusQuotient` with multiplier $1$), $\pi$ is
   invariant under the twist, and $\pi$ of the norm over $n$ twists is $n\,\pi(x)$.
2. `coroot_image`. From `secondCoroot`, step 1 and `firstCoroot`,
   $F(\beta^\vee_{m(i)})=\mu_i\,e_1(\alpha^\vee_i)$.
3. `root_transfer`. If $F(y')=e_1(y)$ then
   $\langle\alpha_i,y\rangle=\mu_i\langle\beta_{m(i)},y'\rangle$. The vector
   $f(e_2 y')$ is fixed by the twist (`fixed`), so the orbit sum in `firstRoot` is
   $d_i$ times a single evaluation, which `secondRoot` relates to $\beta_{m(i)}$.
4. `cartan`. Applying step 3 to $y'=\beta^\vee_{m(l)}$ and $y=\mu_l\alpha^\vee_l$
   gives $\mu_l\langle\alpha_i,\alpha^\vee_l\rangle=
   \mu_i\langle\beta_{m(i)},\beta^\vee_{m(l)}\rangle$.
5. `coroot_reduced`, `coroot_match`. In a reduced root datum with torsion-free
   cocharacter lattice, $p\,\alpha^\vee_j=q\,\alpha^\vee_l$ with $p,q>0$ forces
   $j=l$ and $p=q$; this uses Mathlib's instance `RootPairing.instFlipIsReduced`
   (the coroots of a reduced root pairing form a reduced system). With injectivity of
   $e_1$ and step 2: if $F(\beta^\vee_{m(l)})=c\,e_1(\alpha^\vee_j)$ with $c>0$, then
   $l=j$ and $\mu_l=c$.
6. `matchRoot_reflectionPerm`. Apply $F$ to
   $\beta^\vee_{s_{m(i)}m(l)}=\beta^\vee_{m(l)}-
   \langle\beta_{m(i)},\beta^\vee_{m(l)}\rangle\beta^\vee_{m(i)}$; by steps 2 and 4 the
   result is $\mu_l\,e_1(\alpha^\vee_{s_i l})$. Step 5 gives
   $m(s_i l)=s_{m(i)}m(l)$ and $\mu_{s_i l}=\mu_l$.
7. `exists_weyl_conj`, `multiplier_weyl`. By induction over products of
   reflections (`RootPairing.weylGroup.induction`), every $w$ in the Weyl group of
   $B$ has some $u$ in the Weyl group of $A$ with $m\circ u=w\circ m$ on indices,
   and the multipliers are invariant under the Weyl group of $A$.

## Removing the Weyl corrections

Fix a transport with corrections $w_1,w_2,w'$ and lift $\ell$. Evaluating
`endoscopic` at $\eta^{-1}(e_2 y)$ and using `second` gives
$\ell(f(e_2y))=f(e_2((w_2b)\cdot y))$, and `quotient` then gives
$F((w_2b)\cdot y)=(w'd)\cdot F(y)$ (`transport_lift`). For $y=\beta^\vee_{m(l)}$,
`RootDatumEllipticDescent.coroot_indexEquiv` turns $(w_2b)\cdot\beta^\vee_{m(l)}$ into a
coroot, and `first` turns $(w'd)\cdot(\mu_l e_1\alpha^\vee_l)$ into
$\mu_l\,e_1(\alpha^\vee_{(w_1a)l})$. Step 5 yields
$m((w_1a)l)=(w_2b)\,m(l)$ and $\mu_{(w_1a)l}=\mu_l$ (`transport_matchRoot`).

Choose $u$ for $w_2^{-1}$ as in step 7 and put $v=uw_1$. Then
$m(v(a\,l))=b(m(l))$ for all $l$. Because $a$ and $b$ preserve the simple roots and
$m$ carries the simple roots of $A$ onto those of $B$ (`based`), $v$ preserves the
base of $A$, so $v=1$ by `RootDatumEllipticDescent.weyl_eq_one_of_mem_based`. Hence
$m(a\,l)=b(m(l))$, and $\mu_{a l}=\mu_{w_1(a l)}=\mu_l$ by step 7 and
`transport_matchRoot` (`based_of_transport`). This gives `diagramBasedActions`,
the first conclusion.

## Equivariance over a field of characteristic zero

A field $k$ of characteristic zero is flat over $\mathbb Z$, so scalar extension
preserves injectivity of $\mathbb Z$-linear maps (`baseChange_injective`).

*Semisimple block* (`semisimple_equivariant`). With $y=0$ the splitting identity
reads $\Phi(s\,x)=e_{1,k}(x)$ for $\Phi=\pi_k\circ g_k\circ(e\circ e_2)_k$. Since $s$ is
onto and $e_{1,k}$ is injective, $\Phi$ is injective. As $g\circ e=f$
(`DiagramAmbient.lift`), step 2
gives $\Phi(1\otimes\beta^\vee_{m(i)})=\mu_i\,e_{1,k}(1\otimes\alpha^\vee_i)$, hence
$\mu_i\,s(1\otimes\alpha^\vee_i)=1\otimes\beta^\vee_{m(i)}$. The vectors
$1\otimes\alpha^\vee_i$ span $k\otimes Y_A$ (`span_coroot_tmul`): the map
$\mathbb Q\otimes Y_A\to k\otimes Y_A$ carries the rational span of the coroots,
which is everything by `DiagramSemisimple A`, into their $k$-span, and
$k\otimes Y_A$ is $k$-spanned by $1\otimes Y_A$. On these generators $s\circ a_k$ and
$b_k\circ s$ agree after multiplication by the nonzero scalar $\mu_i$, by the based
intertwining and the invariance of multipliers; so they agree everywhere.

*Central block* (`center_equivariant`). A reflection acts on cocharacters by
$y\mapsto y-\langle\alpha_i,y\rangle\alpha^\vee_i$, so the Weyl group fixes the
central lattice `centralLattice` pointwise (`weyl_central`). With $x=0$ the splitting
identity reads $\Psi(z\,y)=\iota_k(y)$, where $\Psi=\pi_k\circ g_k\circ$
`diagramCentralSum` and $\iota$ is the inclusion of the central lattice of $D'$; as
$z$ is onto and $\iota_k$ injective, $\Psi$ is injective. On central cocharacters
$u$ of $H$ and $v$ of $G$, the transport fields `endoscopic`, `fixed` and `quotient`,
the identity `DiagramAmbient.lift` and the triviality of the corrections $w_H,w_G$
there give $\pi g e\eta(h\cdot u)=(w'd)\cdot\pi g e\eta(u)$ and $\pi g(g\cdot v)=(w'd)\cdot\pi g(v)$; on
the central lattice of $D'$, $(w'd)\cdot\iota(y)=\iota(d\cdot y)$. Extending scalars
(checked on pure tensors) gives
$\Psi(h_k u,g_k v)=(w'd)_k\Psi(u,v)$ and $\iota_k(d_k y)=(w'd)_k\iota_k(y)$. Therefore
$\Psi(z(d_k y))=\iota_k(d_k y)=(w'd)_k\Psi(z\,y)=\Psi(h_k(z\,y)_1,g_k(z\,y)_2)$, and
injectivity of $\Psi$ gives the second equivariance.
