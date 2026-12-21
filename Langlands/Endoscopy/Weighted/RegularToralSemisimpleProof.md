# The adjoint endomorphism of a geometrically regular toral Lie vector at zero: proof

Module `Langlands.Endoscopy.Weighted.RegularToralSemisimpleProof` proves
`Langlands.Endoscopy.Weighted.RationalLie.RegularToralSemisimpleStatement` (module
`Langlands.Endoscopy.Weighted.RegularToralSemisimple`) as the theorem
`Langlands.Endoscopy.Weighted.RationalLie.regularToralSemisimple`. The auxiliary
definition and lemmas are in the namespace
`Langlands.Endoscopy.Weighted.RegularToralSemisimpleProof`.

Let $G$ be an affine group scheme, locally of finite type, over a field $F$ of any
characteristic, and let $x\in\mathfrak g(F)$ (`RationalLie.Space G`) satisfy
`RationalLie.IsRegularToral G x`. The statement asks for $N\in F[X]$ with
$N(0)\neq 0$ and $\operatorname{ad}x\cdot N(\operatorname{ad}x)=0$.

The proof does not compare minimal polynomials over $F$ and over the extension field
$K$ of the predicate. It passes instead through a property that only involves the
bracket: the kernel of $\operatorname{ad}a$ contains the kernel of
$(\operatorname{ad}a)^2$. This property descends along every injective map that
preserves brackets. Over a field it is equivalent, on a finite-dimensional Lie
algebra, to the existence of the polynomial $N$.

## The kernel property

For an element $a$ of a Lie ring $L$, `AdKernelStable a` says that
$[a,[a,w]]=0$ implies $[a,w]=0$ for every $w\in L$.

- `AdKernelStable.of_map`: let $f:L\to L'$ be an injective map with $f(0)=0$ and
  $f[u,v]=[f u,f v]$. If $f(a)$ has the property, so does $a$. Indeed, if
  $[a,[a,w]]=0$ then $[f a,[f a,f w]]=f[a,[a,w]]=0$, hence
  $f[a,w]=[f a,f w]=0=f(0)$, and $[a,w]=0$ by injectivity. The map need not be linear,
  and $L$ and $L'$ may be Lie algebras over different fields.
- `adKernelStable_of_aeval`: over a field $K$, if
  $\operatorname{ad}a\cdot N(\operatorname{ad}a)=0$ with $N(0)\neq 0$, then $a$ has the
  property. Write $N=N(0)+M X$. Since $X N=N X$, also
  $N(\operatorname{ad}a)\circ\operatorname{ad}a=0$. Applied to $w$ with
  $(\operatorname{ad}a)^2w=0$ this gives
  $0=N(0)\,[a,w]+M(\operatorname{ad}a)\bigl((\operatorname{ad}a)^2w\bigr)=N(0)\,[a,w]$,
  so $[a,w]=0$.
- `exists_aeval_of_adKernelStable`: over a field $F$, on a finite-dimensional Lie
  algebra, the property gives $N$. Let $\mu$ be the minimal polynomial of
  $A=\operatorname{ad}a$; it is nonzero because $A$ is integral over $F$. If
  $\mu(0)\neq 0$, take $N=\mu$. Otherwise $\mu=XN$, and $N(0)\neq 0$: if not, then
  $\mu=X^2R$ with $XR\neq 0$. For every $w$ the vector $R(A)w$ is killed by $A^2$, hence
  by $A$, so $XR$ annihilates $A$. Then $\mu$ divides $XR$, which is impossible since
  $\deg XR<\deg\mu$. In both cases $A\cdot N(A)=0$.

## The toral vector

`adKernelStable_toralVector` treats a split pinning `p` of a group $G$, locally of
finite type over a field $k$, and a tangent vector $\xi$ of its torus over $k$ whose
values on all roots are nonzero. For a character $\chi$ of the torus let $c(\chi)\in k$
be the $\varepsilon$-coefficient of the dual-number value $\chi(\xi)$. The hypothesis is
$c(\alpha_i)\neq 0$ for every root $\alpha_i$ (`p.rootDatum.root i`). The lemma proves
`AdKernelStable (toralVector p ξ)` through `adKernelStable_of_aeval`, with
$$N=\prod_i\bigl(X-c(\alpha_i)\bigr)$$
over the finite root index. Then $N(0)=\prod_i(-c(\alpha_i))\neq 0$.

To show that $\operatorname{ad}\xi\cdot N(\operatorname{ad}\xi)$ vanishes, it suffices
to check it on every weight space, since by `isInternal_weightSpace_of_isSplitTorus`
the weight spaces of the split torus span $\mathfrak g(k)$. Let $v$ lie in the weight
space of $\chi$. By `GeometricLie.toral_bracket`, $\operatorname{ad}\xi$ acts on
$v$ by $c(\chi)$. Hence, by `Module.End.aeval_apply_of_mem_apply_eq_smul`,
$\operatorname{ad}\xi\cdot N(\operatorname{ad}\xi)$ sends $v$ to
$N(c(\chi))\,c(\chi)\,v$. This is zero in each case:

- if the weight space of $\chi$ is zero, then $v=0$;
- if $c(\chi)=0$, the scalar is zero;
- otherwise $\chi\neq 0$, because $\chi=0$ has value $1$ (`Lie.characterValue_zero`)
  and so $c(0)=0$. Then $\chi$ lies in `roots p.inclusion`, the nonzero characters with
  nonzero weight space. By the second clause of `p.isRootDatum` this set is the range of
  `p.rootDatum.root`. So $\chi=\alpha_i$ for some $i$, and $N(c(\alpha_i))=0$.

## Descent to the rational vector

`adjoint_injective` shows that conjugation $\operatorname{Ad}(g)$ by a point
$g\in G(K)$ is injective on the Lie algebra, since $\operatorname{Ad}(g^{-1})$ inverts it.

`regularToralSemisimple` unpacks `IsRegularToral G x`. It gets a field extension $K$, a
split pinning `p` of $G_K$, a tangent vector $\xi$ of its torus with nonzero values on
all roots, and $g\in G(K)$. These satisfy $\operatorname{Ad}(g)\,x_K=E(\tau)$. Here
$x_K$ is `(GeometricLie.extend K G x).val`, the image of $x$ under
`lieKernelMapLinear G (Algebra.ofId F K)`; $\tau$ is `toralVector p ξ`; and $E$ is
`Lie.kernelBaseChangeLinearEquiv F K G K`. The kernel property passes along a chain
of four elements:

1. $\tau$ has the property by `adKernelStable_toralVector`.
2. $E(\tau)$ has it by `AdKernelStable.of_map` applied to the inverse of
   `Lie.kernelBaseChangeLieEquiv F K G`. This is the Lie algebra equivalence whose
   linear equivalence is $E$, so its inverse is injective, preserves brackets and sends
   $E(\tau)$ to $\tau$.
3. $x_K$ has it by `AdKernelStable.of_map` applied to $\operatorname{Ad}(g)$, which is
   injective by `adjoint_injective` and preserves brackets by `Lie.adjoint_lie`.
4. $x$ has it by `AdKernelStable.of_map` applied to
   `lieKernelMapLinear G (Algebra.ofId F K)`. This map is injective by
   `Lie.lieKernelMapLinear_base_injective` and preserves brackets by
   `Lie.lieKernelMapLinear_lie`.

Finally $\mathfrak g(F)$ is finite-dimensional over $F$ by the instance
`Lie.finiteDimensional_lieKernel`, which uses that $G$ is locally of finite type.
So `exists_aeval_of_adKernelStable` gives the polynomial $N$. No step uses the
characteristic of $F$.
