# Fundamental cocycles with coefficients in maps from a lattice

Let $G$ be finite, let $X$ be a finite free integral lattice with $G$-action and let $A$ be an integral representation. Let $c$ be a two-cocycle in $A$ whose class satisfies `Tate.IsTateClass`. The two lemmas give cochain versions of Tate–Nakayama in the coordinates needed to compare a divisor with a two-cocycle.

Identify $A\otimes X^\vee$ with $\operatorname{Hom}(X,A)$ by taking $a\otimes y$ to $x\mapsto y(x)a$. The tensor action takes a map $f$ to $x\mapsto g f(g^{-1}x)$, by `asMaps_action` of `LatticeCupDetection`. The same module supplies the change from integers to the lifted integers used for group cohomology.

* `forms` transports `TorusClass.tensor_surj` along this identification. Each two-cocycle $z$ of maps has the form $z(g,h)(x)=l(x)c(g,h)+(\partial b)(g,h)(x)$ with $l:X\to\mathbb Z$ invariant. The cochain in `tensor_surj` compares the cocycles in the opposite direction, so take its negative.
* `sections` deals with the equation $\partial b=l c$. Applying `KottwitzFinite.section_surj` to the tensor cochain gives a form $y$ whose norm is $l$, and a tensor corresponding to $v:X\to A$, with
  $$
  b(g)(x)-\sum_{t\in G}y((gt)^{-1}x)c(g,t)=g v(g^{-1}x)-v(x).
  $$
  Evaluation commutes with the finite sums in both the norm and the section cochain. This yields the two identities for the same $y$.
