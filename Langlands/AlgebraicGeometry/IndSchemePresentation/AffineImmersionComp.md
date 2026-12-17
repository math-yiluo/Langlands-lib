# Proof: isomorphisms and composites of closed immersions and immersions on affine tests

The theorem `Langlands.affineImmersionComp` proves
`Langlands.AffineImmersionCompStatement` at universes `u` and `v`. For natural
transformations $\alpha : F'' \to F'$ and $\beta : F' \to F$ of functors from
commutative $k$-algebras to `Type v` it shows

1. an isomorphism is a closed immersion on affine tests
   (`Langlands.IsClosedImmersionOnAffines`);
2. if $\alpha$ and $\beta$ are closed immersions on affine tests, so is
   $\alpha \gg \beta$;
3. if $\alpha$ is an immersion on affine tests (`Langlands.IsImmersionOnAffines`)
   and $\beta$ is a closed immersion on affine tests, then $\alpha \gg \beta$ is an
   immersion on affine tests.

The argument is elementary commutative algebra: the closed subscheme $V(I)$ of
$\operatorname{Spec} A$ cut out by $\beta$ at a point $x$ is
$\operatorname{Spec}(A/I)$, and the condition imposed by $\alpha$ is read on
$A/I$ and pulled back to $A$.

## Isomorphisms

Every component $\alpha_A$ of an isomorphism is bijective
(`CategoryTheory.isIso_iff_bijective`). Injectivity is the first condition, and
for the second the zero ideal $\bot$ works: every element of $F(B)$ lies in the
range of $\alpha_B$, and every map kills $\bot$.

## Auxiliary constructions

The namespace `Langlands.AffineImmersionComp` holds the helpers.

- `quot A I` is the quotient map $A \to A/I$ as a morphism of `CommAlgCat k`, and
  `desc I f h` is the map $A/I \to B$ induced by $f : A \to B$ when $f$ kills $I$
  (`Ideal.Quotient.liftₐ`). The lemma `quot_desc` records
  `quot A I ≫ desc I f h = f`, and `le_ker_quot` that the quotient map kills $I$.
- `le_ker_desc_iff`: an ideal $I'$ of $A/I$ is killed by `desc I f h` exactly when
  its preimage $I'' = \pi^{-1}(I')$ in $A$ is killed by $f$, where
  $\pi : A \to A/I$ is the quotient map. The lemma `le_comap_mk` gives
  $I \le I''$.
- `image_desc`: the image of a set $s' \subseteq A/I$ under `desc I f h` is the
  image under $f$ of its preimage $\pi^{-1}(s')$, since $\pi$ is surjective.
- `core`: suppose $\beta$ has injective components and, at the point
  $x \in F(A)$, the ideal $I$ satisfies: $F(f)(x)$ lies in the range of $\beta_B$
  exactly when $f$ kills $I$. Since the quotient map kills $I$, the image of $x$
  over $A/I$ is $\beta(x')$ for some $x' \in F'(A/I)$. By naturality,
  $F(f)(x) = \beta_B(F'(\mathrm{desc}\,I\,f\,h)(x'))$ whenever $f$ kills $I$, and
  injectivity of $\beta_B$ then gives: $F(f)(x)$ lies in the range of
  $(\alpha \gg \beta)_B$ exactly when $f$ kills $I$ and
  $F'(\mathrm{desc}\,I\,f\,h)(x')$ lies in the range of $\alpha_B$.

## Composites

In parts 2 and 3 the components of $\alpha \gg \beta$ are injective as
composites of injective maps. Given $x \in F(A)$, take the ideal $I$ of $\beta$ at
$x$ and the point $x'$ of `core`, then the data of $\alpha$ at $x'$ over $A/I$:

- in part 2, an ideal $I'$ of $A/I$; the ideal $\pi^{-1}(I')$ of $A$ works, by
  `le_ker_desc_iff`, with `le_comap_mk` supplying that $f$ kills $I$ whenever it
  kills $\pi^{-1}(I')$;
- in part 3, an ideal $I'$ and a set $s'$ of $A/I$; the ideal $\pi^{-1}(I')$ and
  the set $\pi^{-1}(s')$ work, the condition on $s'$ being transported by
  `image_desc`.
