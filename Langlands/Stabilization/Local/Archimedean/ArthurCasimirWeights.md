# Weight spaces, invariant forms and twists of a split Cartan subalgebra

This module collects facts about the weight spaces of a split Cartan
subalgebra $\mathfrak h$ of a complex Lie algebra $\mathfrak g$ that the
proof of `Langlands.Stabilization.Local.Archimedean.ArthurCasimirStatement`
(Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.1.7, identifier `moeglin-waldspurger-2016-twisted-stabilization-2`) uses.
The proof is in `ArthurCasimirProof.lean`. All declarations are internal
lemmas in the namespace
`Langlands.Stabilization.Local.Archimedean.ArthurCasimir`. They are standard
facts of Lie theory, proved here from the Library's definitions
(`LieModule.weightSpace`, `rootSubmodule`, `twistOrbitLength`,
`twistRootValue`, `Langlands.Algebra.HarishChandra.WeightBasis`).

## Invariant forms

Let $B$ be a bilinear form on $\mathfrak g$ with
$B([x,y],z)=B(x,[y,z])$.

- `form_eq_zero_of_add_ne_zero`: if $x\in\mathfrak g_\chi$,
  $y\in\mathfrak g_\psi$ and $\chi+\psi\neq0$, then $B(x,y)=0$. For $h$ with
  $\chi(h)+\psi(h)\ne0$, invariance gives
  $(\chi(h)+\psi(h))B(x,y)=B([h,x],y)+B(x,[h,y])=0$.
- `dualBasis_mem_weightSpace`: if $B$ is nondegenerate and $(b_i)$ is a basis
  with $b_i\in\mathfrak g_{w_i}$, the $B$-dual basis vector $b_i^\vee$ (with
  $B(b_i^\vee,b_j)=\delta_{ij}$) lies in $\mathfrak g_{-w_i}$. Invariance
  gives $B([h,b_i^\vee]+w_i(h)b_i^\vee,\,b_j)=0$ for every $j$, and
  nondegeneracy gives $[h,b_i^\vee]=-w_i(h)b_i^\vee$.
- `weight_eq_of_mem`: a nonzero vector lies in at most one weight space.

## The action of a twist on weights

Let $\sigma$ be a Lie algebra automorphism of the finite-dimensional
$\mathfrak g$ with $\sigma(\mathfrak h)\subseteq\mathfrak h$.

- `cartanTwist`: the restriction of $\sigma$ to $\mathfrak h$, a linear
  equivalence (injective, hence bijective, endomorphism of $\mathfrak h$).
- `twistWeight`: $(\sigma\chi)(h)=\chi(\sigma^{-1}h)$. It is injective,
  commutes with negation (`twistWeight_neg`, `iterate_twistWeight_neg`), and
  does not change the values at points of $\mathfrak h$ fixed by $\sigma$
  (`iterate_twistWeight_apply_of_fixed`).
- `map_mem_weightSpace`, `pow_mem_weightSpace`: $\sigma^k$ maps
  $\mathfrak g_\chi$ into $\mathfrak g_{\sigma^k\chi}$.
- `form_pow`: if $\sigma$ preserves $B$, so does every power $\sigma^k$.
- `map_pow_weightSpace_eq_iff`: for $\mathfrak g_\chi\neq0$,
  $\sigma^n(\mathfrak g_\chi)=\mathfrak g_\chi$ if and only if
  $\sigma^n\chi=\chi$ (the image is the weight space of $\sigma^n\chi$, of the
  same dimension).

Assume moreover that $\mathfrak h$ is a split Cartan subalgebra
(`IsSplitCartan`).

- `exists_iterate_twistWeight_eq`: the orbit of a weight $\chi$ with
  $\mathfrak g_\chi\neq0$ is finite, as only finitely many weights have
  nonzero weight spaces. So some $n\ge1$ has $\sigma^n\chi=\chi$.
- `twistOrbitLength_spec`: $n_\chi=$ `twistOrbitLength H σ χ` is positive,
  $\sigma^{n_\chi}\chi=\chi$, and no $0<k<n_\chi$ has $\sigma^k\chi=\chi$.
  Hence `iterate_twistWeight_ne`: the weights $\sigma^k\chi$, $0\le k<n_\chi$,
  are distinct.
- `twistRootValue_spec`: for a root $\chi$ (nonzero with
  $\mathfrak g_\chi\neq0$), $\sigma^{n_\chi}$ acts on $\mathfrak g_\chi$ by the
  scalar $c_\chi=$ `twistRootValue H σ χ`. Root spaces of a split Cartan
  subalgebra are lines (`IsSplitCartan.finrank_weightSpace`), and
  $\sigma^{n_\chi}$ preserves $\mathfrak g_\chi$.
- `orbit_form_sum`: if $\sigma$ preserves the invariant form $B$,
  $e\in\mathfrak g_\chi$ and $d\in\mathfrak g_{-\chi}$, then
  \[
   \sum_{k,l<n_\chi}B(\sigma^ke,\sigma^ld)=n_\chi\,B(e,d).
  \]
  For $k\ne l$ the weights $\sigma^k\chi$ and $\sigma^l(-\chi)=-\sigma^l\chi$
  do not add up to zero, so those terms vanish. The $n_\chi$ diagonal terms
  equal $B(e,d)$ by `form_pow`.

## The decomposition $\mathfrak g=\mathfrak h\oplus\mathfrak q$

Here $\mathfrak q=$ `rootSubmodule H` is the sum of the nonzero weight spaces.

- `weightSpace_le_rootSubmodule`: $\mathfrak g_\chi\subseteq\mathfrak q$ for
  $\chi\neq0$.
- `rootSubmodule_eq_span`, `cartan_eq_span`: for a weight basis,
  $\mathfrak q$ is spanned by the basis vectors of nonzero weight and
  $\mathfrak h$ by those of weight zero.
- `isCompl_cartan_rootSubmodule`: $\mathfrak g=\mathfrak h\oplus\mathfrak q$.
- `form_cartan_rootSubmodule_eq_zero`: an invariant form pairs $\mathfrak q$
  and $\mathfrak h$ trivially (by `form_eq_zero_of_add_ne_zero`).
- `mem_cartan_of_central`: the centre of $\mathfrak g$ lies in
  $\mathfrak h$: a central element lies in the weight space of the weight
  $0$, which is $\mathfrak h$ (`IsSplitCartan.weightSpace_zero`).
