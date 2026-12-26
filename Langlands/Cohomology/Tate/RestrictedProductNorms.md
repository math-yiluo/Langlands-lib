# Invariant tensors of a restricted product modulo norms

The module `Langlands.Cohomology.Tate.RestrictedProductNorms` (namespace
`Langlands.Tate.RestrictedNorms`) studies, for a finite group $G$ and a representation $X$ of $G$
whose underlying module is finite and free, the invariants of $A\otimes X$ modulo norms when $A$
is a restricted product, and the corresponding statement for coinduced modules (Shapiro's lemma
in degree zero of Tate cohomology). Throughout, the norm of $G$ on a representation $M$ is
$N_G=\sum_{g\in G}g$ (Mathlib's `Representation.norm`), and `normImage M` is the submodule of
$M^G$ of norms.

## Tensors with a finite free module

For a commutative ring $R$ and a finite free $R$-module $X$, `expand R X A` is the
$R$-linear isomorphism $A\otimes_R X\cong A^{\,k}$ given by the coordinates in the chosen basis
`basisX R X` (`Module.Free.chooseBasis`) of $X$, indexed by `Idx R X`. It is natural in $A$
(`expand_map`), which gives:

- `tensor_eq_zero_of_components`: if a family of linear maps $f_i\colon A\to B_i$ is jointly
  injective, a tensor $s\in A\otimes X$ with $(f_i\otimes 1)(s)=0$ for all $i$ is zero;
- `tensor_map_injective`: $f\otimes 1$ is injective when $f$ is;
- `tensor_exists_components`: a family $q_i\in B_i\otimes X$ is of the form
  $(f_i\otimes 1)(s)$ as soon as, for each basis index, the coordinates of the $q_i$ are
  simultaneously of the form $f_i(a)$;
- `tensor_mem_range`: if the basis coordinates of $(f\otimes 1)(s)$ lie in the range of $j$,
  then $(f\otimes 1)(s)=(j\otimes 1)(y)$ for some $y$.

For a morphism of representations $f\colon A\to B$, `tensorMap X f` is $f\otimes 1$ on the
underlying modules of $A\otimes X\to B\otimes X$; it commutes with the action of $G$
(`tensorMap_comm`) and with the norm (`tensorMap_norm`).

## Restricted products

Let $A$ be the restricted product of representations $P_i$ with respect to subrepresentations
$U_i$, through components $\pi_i\colon A\to P_i$ (the Library's
`Langlands.Cohomology.IsRestrictedProduct`), and let $\sigma_i\colon P_i\to A$ be morphisms with
$\pi_i\sigma_i=1$ and $\pi_{i'}\sigma_i=0$ for $i'\ne i$.

**`exists_sum_blocks`.** Suppose that, for all but finitely many $i$, every invariant of
$U_i\otimes X$ is a norm. Then for every invariant $t$ of $A\otimes X$ there are a finite set
$S$ of indices and an element $n$ of $A\otimes X$ with
$$t=\sum_{i\in S}(\sigma_i\pi_i\otimes 1)(t)+N_G(n).$$

*Proof.* Let $S$ consist of the indices at which some basis coordinate of $t$ has its
component outside $U_i$, together with the finitely many exceptional indices; it is finite by
the finiteness axiom of the restricted product. Put $r=t-\sum_{i\in S}(\sigma_i\pi_i\otimes1)(t)$.
By the orthogonality of the sections, $(\pi_i\otimes1)(r)$ is $0$ for $i\in S$ and
$(\pi_i\otimes 1)(t)$ for $i\notin S$. For $i\notin S$ this component is $(j_i\otimes1)(y_i)$
with $y_i$ invariant (`tensor_mem_range`, injectivity of $j_i\otimes1$), hence
$y_i=N_G(n_i)$ by hypothesis. The existence axiom of the restricted product, applied basis
coordinate by basis coordinate (`tensor_exists_components`), gives $n$ with components $0$ on
$S$ and $(j_i\otimes1)(n_i)$ outside $S$. Then $r$ and $N_G(n)$ have the same components, so
they are equal by `tensor_eq_zero_of_components`.

## Coinduced modules

Let $\varphi\colon H\to G$ be an injective homomorphism of finite groups and $M$ a
representation of $H$; `Rep.coind φ M` is Mathlib's coinduced representation, of functions
$f\colon G\to M$ with $f(\varphi(h)g)=h\cdot f(g)$. `extend φ hφ M` sends $u\in M$ to the
function supported on $\varphi(H)$ with value $h\cdot u$ at $\varphi(h)$ (`extendFun`), and
`evalAt φ M g` is evaluation at $g$.

- `coind_tensor_ext`: two invariants of $\operatorname{Coind}_\varphi M\otimes X$ with the same
  image under $\mathrm{ev}_1\otimes1$ are equal, because $(\mathrm{ev}_g\otimes1)(s)$ is
  obtained from $(\mathrm{ev}_1\otimes1)(g s)$ by the action of $g^{-1}$ on $X$
  (`evalAt_tensor`).
- `evalAt_one_extend_tensor`: $(\mathrm{ev}_1\otimes 1)\bigl(g\cdot(\mathrm{extend}\otimes1)(m)\bigr)$
  is $h\cdot m$ if $g=\varphi(h)$ and $0$ if $g\notin\varphi(H)$.
- **`coind_tensor_mem_normImage`** (Shapiro's lemma for norms): if every invariant of
  $M\otimes\operatorname{Res}_\varphi X$ is a norm for $H$, every invariant $y$ of
  $\operatorname{Coind}_\varphi M\otimes X$ is a norm for $G$. Indeed
  $(\mathrm{ev}_1\otimes1)(y)$ is an $H$-invariant, equal to $N_H(m)$; summing the previous
  formula over $G$ shows that $N_G\bigl((\mathrm{extend}\otimes1)(m)\bigr)$ has the same image
  under $\mathrm{ev}_1\otimes 1$ as $y$, so the two agree.

## Mathematical origin

These are the elementary steps of the reduction of the cohomology of the idèles of a Galois
extension to local cohomology, in degree zero and with coefficients tensored by a lattice: the
idèles form a restricted product of coinduced modules of the decomposition groups, the
unramified integral blocks have trivial Tate cohomology, and Shapiro's lemma passes from the
global group to a decomposition group. The Library's module
`Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.IdeleDecomposition` carries out
the same reduction for ordinary cohomology in positive degrees
(`IsRestrictedProduct.eq_zero_of_map_eq_zero`). The proofs in this module are internal and
explicit: they work with basis coordinates of tensors and do not use dimension shifting.
