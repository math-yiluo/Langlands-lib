# Detecting an isomorphism on the closed fibre: proof

`Langlands.AlgebraicGeometry.LocalFiniteFlatIso.localFiniteFlatIso.{u}` proves
exactly `Langlands.AlgebraicGeometry.LocalFiniteFlatIsoStatement.{u}`, stated in
the module `Langlands.AlgebraicGeometry.LocalFiniteFlatIso`. Let $R$ be a local
ring with maximal ideal $\mathfrak m$ (the statement also assumes $R$
Noetherian). Let $p:X\to\operatorname{Spec}R$ and $q:Y\to\operatorname{Spec}R$
be finite and flat, and let $g:Y\to X$ satisfy $p\circ g=q$. Suppose that for
every scheme $Z$, every $b:Z\to\operatorname{Spec}(R/\mathfrak m)$ and every
$x:Z\to X$ lying over $b$ there is exactly one $y:Z\to Y$ with $g\circ y=x$.
Then $g$ is an isomorphism. The universe parameter `u` is arbitrary.

The Lean proof uses neither the Noetherian hypothesis nor the flatness of $p$:
finiteness of $p$ and finiteness and flatness of $q$ suffice. The proof is the
finite free module criterion described in the statement's Markdown page and has
three steps.

## Step 1: modules over a local ring

`surjective_of_surjective_mod` is Nakayama's lemma in the form needed here. If
$f:M\to N$ is linear over the local ring $R$, $N$ is finite, and every $n\in N$
differs from some $f(m)$ by an element of $\mathfrak m N$, then $f$ is
surjective. The hypothesis says $N\le f(M)+\mathfrak m N$, and Mathlib's
`Submodule.le_of_le_smul_of_le_jacobson_bot` gives $N\le f(M)$, since
$\mathfrak m$ lies in the Jacobson radical of $R$.

`bijective_of_bijective_mod` takes $R$-algebras $A$ and $B$, with $A$ finite and
$B$ finite and flat, and an $R$-algebra map $\varphi:A\to B$ with two properties:

- surjectivity modulo $\mathfrak m$: every $b\in B$ differs from some
  $\varphi(a)$ by an element of $\mathfrak m B$;
- injectivity modulo $\mathfrak m$: if $\varphi(a)\in\mathfrak m B$ then
  $a\in\mathfrak m A$.

Here $\mathfrak m A$ and $\mathfrak m B$ are the extended ideals, which
`Ideal.smul_top_eq_map` identifies with the submodules $\mathfrak m\cdot A$ and
$\mathfrak m\cdot B$. The conclusion is that $\varphi$ is bijective. The first
property and Nakayama make $\varphi$ surjective. Mathlib's
`Module.free_of_flat_of_isLocalRing` makes $B$ free, hence projective, so
`Module.projective_lifting_property` gives an $R$-linear section
$s:B\to A$ with $\varphi\circ s=\mathrm{id}_B$. For $a\in A$ the element
$a-s(\varphi(a))$ is killed by $\varphi$, so by the second property it lies in
$\mathfrak m A$. Nakayama, applied to $s$ and the finite module $A$, makes $s$
surjective. Writing $a=s(b)$ and $a'=s(b')$, the equation
$\varphi(a)=\varphi(a')$ gives $b=b'$, so $\varphi$ is injective.

## Step 2: the affine case

`bijective_of_closedFibre` treats $X=\operatorname{Spec}A$ and
$Y=\operatorname{Spec}B$, with structure maps given by ring maps
$f_A:R\to A$ and $f_B:R\to B$ and with $g=\operatorname{Spec}\varphi$ for a ring
map $\varphi:A\to B$ satisfying $\varphi\circ f_A=f_B$. Assume that $f_A$ is
finite and $f_B$ is finite and flat. Write $I_A=\mathfrak m A$ and
$I_B=\mathfrak m B$. The scheme $\operatorname{Spec}(R/\mathfrak m^{0+1})$ is
`AdicAffinePoints.quotientSpec (maximalIdeal R) 0`, and its map to
$\operatorname{Spec}R$ is `AdicAffinePoints.quotientMap (maximalIdeal R) 0`.
The hypothesis is applied to two test schemes.

First take $Z=\operatorname{Spec}(A/I_A)$, with $x$ the closed immersion into
$\operatorname{Spec}A$ and $b$ induced by
$R/\mathfrak m\to A/I_A$ (`Ideal.quotientMap`). Only the existence part of the
hypothesis is used. It gives $y$, and its ring map
$\psi=$ `Spec.preimage y` $:B\to A/I_A$ satisfies $\psi\circ\varphi=\pi_A$, the
quotient map, by faithfulness of `Spec` (`Spec.map_injective`). Then $\psi$
kills $f_B(\mathfrak m)=\varphi(f_A(\mathfrak m))$, hence kills $I_B$. If
$\varphi(a)\in I_B$, then $\pi_A(a)=\psi(\varphi(a))=0$, which gives injectivity
modulo $\mathfrak m$.

Next take $Z=\operatorname{Spec}(B/I_B)$, with $x$ the composite
$\operatorname{Spec}(B/I_B)\to\operatorname{Spec}B\to\operatorname{Spec}A$ and
$b$ induced by $R/\mathfrak m\to B/I_B$. Two maps $Z\to\operatorname{Spec}B$
lie over $x$. One is the closed immersion, with ring map $\pi_B$. The other has
ring map $\bar\varphi\circ\psi$, where $\bar\varphi:A/I_A\to B/I_B$ is induced
by $\varphi$; it lies over $x$ because
$\bar\varphi\circ\psi\circ\varphi=\bar\varphi\circ\pi_A=\pi_B\circ\varphi$.
Uniqueness gives $\pi_B=\bar\varphi\circ\psi$. For $b\in B$ choose $a$ with
$\pi_A(a)=\psi(b)$. Then $\pi_B(b)=\bar\varphi(\pi_A(a))=\pi_B(\varphi(a))$,
which gives surjectivity modulo $\mathfrak m$.

With $A$ and $B$ made into $R$-algebras through $f_A$ and $f_B$,
`bijective_of_bijective_mod` shows that $\varphi$ is bijective.

## Step 3: reduction to the affine case

In `localFiniteFlatIso`, finite morphisms are affine, so
`isAffine_of_isAffineHom` makes $X$ and $Y$ affine. The isomorphisms
`X.isoSpec` and `Y.isoSpec` identify them with the spectra of
$A=\Gamma(X,\top)$ and $B=\Gamma(Y,\top)$. `Spec.preimage` produces ring maps
$f_A$, $f_B$ and $\varphi$ whose spectra are the transported maps
`X.isoSpec.inv ≫ p`, `Y.isoSpec.inv ≫ q` and
`Y.isoSpec.inv ≫ g ≫ X.isoSpec.hom`. Faithfulness of `Spec` and $p\circ g=q$
give $\varphi\circ f_A=f_B$. Finiteness and flatness pass to the ring maps by
`IsFinite.SpecMap_iff` and `Flat.SpecMap_iff`, because composing with an
isomorphism preserves both properties. The closed-fibre hypothesis is
transported along the same isomorphisms: a lift $y$ for $g$ corresponds to the
lift `y ≫ Y.isoSpec.hom` for the transported map, and uniqueness transfers in
the same way. Step 2 makes $\varphi$ bijective, so it is an isomorphism of
commutative rings (`ConcreteCategory.isIso_iff_bijective`). Its spectrum
`Y.isoSpec.inv ≫ g ≫ X.isoSpec.hom` is therefore an isomorphism, and so is $g$.

## Origin

The statement isolates a step in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.5, printed pp. 43–44, around Lemma 3.5.2
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`), as recorded
in the statement's Markdown page. The proof above uses only standard commutative
algebra: Nakayama's lemma and the freeness of finite flat modules over a local
ring. The helper declarations are steps of this argument, not separately
attributed results of the source.
