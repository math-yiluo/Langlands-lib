# Closed and locally closed subfunctors on affine tests

Let $k$ be a commutative ring and let $F, F'$ be functors from commutative
$k$-algebras to sets, viewed as presheaves on affine $k$-schemes. This file
expresses, for a natural transformation $\alpha : F' \to F$, that $F'$ is a
closed, respectively locally closed, subfunctor of $F$, testing only with
affine schemes.

`Langlands.IsClosedImmersionOnAffines α` asks two things.

1. Each map $\alpha_A : F'(A) \to F(A)$ is injective.
2. For every $k$-algebra $A$ and every $x \in F(A)$ there is an ideal
   $I \subseteq A$ such that, for every map of $k$-algebras $f : A \to B$,
   the element $F(f)(x)$ lies in the image of $\alpha_B$ if and only if
   $I \subseteq \ker f$.

Condition 2 says that the fibre product $F' \times_{F} \operatorname{Spec} A$,
formed along the point $x$, is represented on affine tests by the closed
subscheme $V(I)$ of $\operatorname{Spec} A$: a map
$\operatorname{Spec} B \to \operatorname{Spec} A$ factors through $V(I)$
exactly when $f$ kills $I$. Condition 1 makes $\alpha$ a monomorphism of
presheaves.

`Langlands.IsImmersionOnAffines α` has the same injectivity condition. In
place of condition 2 it asks for an ideal $I$ and a set $s$ of elements of
$A$ such that $F(f)(x)$ lies in the image of $\alpha_B$ if and only if
$I \subseteq \ker f$ and the elements $f(a)$, $a \in s$, generate the unit
ideal of $B$. The second condition says that
$\operatorname{Spec} B \to \operatorname{Spec} A$ factors through the open
subscheme $\bigcup_{a \in s} D(a)$. So the fibre product is represented by
the locally closed subscheme $V(I) \cap \bigcup_{a \in s} D(a)$. Every
locally closed subscheme of $\operatorname{Spec} A$ has this form: it is
open in a closed subscheme $V(I)$, and an open subset of $V(I)$ is a union of
basic opens of $V(I)$, which are the traces of basic opens $D(a)$ of
$\operatorname{Spec} A$.

The theorem `IsClosedImmersionOnAffines.isImmersionOnAffines` takes
$s = \{1\}$: a closed immersion on affine tests is an immersion on affine
tests.

## Provenance

These are the relative representability conditions for monomorphisms of
presheaves by closed immersions and by immersions, written for presheaves on
affine schemes because the functors of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §§3.1–3.3, pp. 39–42, are
given on affine test schemes. They are the hypotheses under which a closed or
locally closed subfunctor of an ind-scheme is again an ind-scheme. In §3.2,
p. 40 (Proposition 3.2.1), the affine Springer fibre is a closed subfunctor of
the affine Grassmannian. A locally closed subfunctor is the form in which the
affine Grassmannian of a smooth affine group embeds into that of a general
linear group with quasi-affine quotient. The definitions involve no
presentation and assert no existence.
