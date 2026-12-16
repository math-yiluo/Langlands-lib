# Frame realizations are equivalences

The module `Langlands.GroupScheme.GLFrame.EquivalenceProof` proves
`GLFrame.EquivalenceStatement`. Fix a natural number $r$, a realization
`F : Realization r` and a commutative ring $R$. The functor `F.functor R` goes from finite
projective $R$-modules of constant rank $r$ to fppf torsors for $\mathrm{GL}_r$ over
$\operatorname{Spec} R$. The module proves that this functor is full, faithful and
essentially surjective.

The theorem `GLFrame.equivalence_of` derives the statement from two inputs about matrix
cocycles over a faithfully flat $R$-algebra:

- `GLFrame.CocycleDescentStatement`: every cocycle has a solution on some module;
- `GLFrame.RecognitionStatement`: two solutions of one cocycle are related by a unique
  module isomorphism.

The theorem `GLFrame.equivalence` applies `equivalence_of` to the proofs
`GLFrame.cocycleDescent` (module `GLFrame.CocycleDescent`) and `GLFrame.recognition`
(module `GLFrame.RecognitionProof`) of those statements. The argument
is fpqc descent for vector bundles, in the form given by the frame formalism of the
modules `GLFrame.Cocycle` and `GLFrame.Recognition`.

## Equivariant maps of torsors are isomorphisms

Let $X$ and $Y$ be fppf torsors under a group scheme $G$ over $S$, and let
$\psi : X \to Y$ be an equivariant morphism over $S$.

`FppfTorsor.isIso_whiskerRight` proves that $\psi \times \mathrm{id}_X :
X \times_S X \to Y \times_S X$ is an isomorphism. The proof checks bijectivity on
$Z$-points for every $Z$ over $S$, using that the action map
$(g, x) \mapsto (g x, x)$ of each torsor is an isomorphism.

- Surjectivity: for $(y, x)$ let $g$ be the unique point with $g\,\psi(x) = y$. Then
  $(g x, x)$ maps to $(y, x)$.
- Injectivity: suppose $(u_1, u_2)$ and $(v_1, v_2)$ have the same image. Then
  $u_2 = v_2$. The points $g$ and $g'$ with $g u_2 = u_1$ and $g' u_2 = v_1$ both
  carry $\psi(u_2)$ to $\psi(u_1) = \psi(v_1)$. They are equal by uniqueness in $Y$, so
  $u_1 = v_1$.

`FppfTorsor.isIso_of_equivariant` proves that $\psi$ itself is an isomorphism. The
square formed by $\psi \times \mathrm{id}_X$, the two first projections and $\psi$ is
a pullback (`IsPullback.of_right`, pasted with the pullback square of
$Y \times_S X$). The first projection $Y \times_S X \to Y$ is a base change of the
structure morphism of $X$. Hence it is surjective, flat and locally of finite
presentation. Mathlib's instance in `Mathlib.AlgebraicGeometry.Morphisms.FlatDescent`
says that isomorphisms descend along such morphisms
(`MorphismProperty.of_isPullback_of_descendsAlong`). So the underlying morphism of
schemes of $\psi$ is an isomorphism. The forgetful functor from schemes over $S$
reflects isomorphisms, so $\psi$ is an isomorphism over $S$.

`GLFrame.equivariant_of_affine` reduces equivariance to affine tests. Let $\psi$ be a
morphism between schemes over $\operatorname{Spec} R$ with $G$-actions. Suppose
$G \times X$ is affine and $\psi$ commutes with the action on every $S$-point, for
every $R$-algebra $S$. Then $G \times X$ is isomorphic to such an affine test
(`essImage_algSpec`), so the universal pair (the two projections of $G \times X$)
commutes with $\psi$. Every pair $(g, x)$ factors through the universal pair.

## Affine charts and the transition cocycle

Every structure morphism of a torsor is affine (`FppfTorsor.affine`), because the
general linear group is affine over $\operatorname{Spec} R$. So every torsor $X$ is
an affine scheme. By `essImage_algSpec` it is isomorphic over $\operatorname{Spec} R$
to $\operatorname{Spec} A$ for an $R$-algebra $A$. A `GLFrame.Chart X` records such an
$A$ together with the isomorphism.

- `testMap g` is the morphism $\operatorname{Spec} T \to \operatorname{Spec} S$ of
  affine tests induced by an algebra map $g : S \to T$.
- `Chart.pt x` is the $S$-point $\operatorname{Spec} S \to \operatorname{Spec} A
  \cong X$ of an algebra map $x : A \to S$.
- `Chart.pt_surjective` proves that every $S$-point of $X$ has this form, because
  `algSpec` is fully faithful.
- `Chart.faithfullyFlat` proves that $A$ is faithfully flat over $R$. The morphism
  $\operatorname{Spec} A \to \operatorname{Spec} R$ is isomorphic to the structure
  morphism of $X$, which is flat and surjective. Mathlib's
  `flat_and_surjective_SpecMap_iff` then applies.

`Chart.cocycle` is the transition cocycle of the chart. For $x, y : A \to S$ its matrix
is `matrix r (test S)` of the unique point $g$ of $\mathrm{GL}_r$ with
$g \cdot \mathrm{pt}\,x = \mathrm{pt}\,y$ (`torsorDiff`).

- Naturality in $S$ follows from uniqueness of $g$ and from `GLFrame.matrix_testMap`.
  That lemma says matrices of points commute with restriction along algebra maps
  (`GeneralLinear.affinePointsEquiv_naturality`).
- The cocycle identity $C(y, z)\,C(x, y) = C(x, z)$ follows from uniqueness of $g$.

`Realization.point_testMap` restates the naturality axiom `F.natural` for restriction
along `testMap`.

`Chart.solution` builds a solution from an equivariant morphism
$\psi : X \to F(P)$: it assigns to $x$ the frame `F.point P (test S)` of
$\mathrm{pt}\,x \gg \psi$. These frames form a `GLFrame.Solution` of the transition
cocycle on $P$.

- Naturality follows from `point_testMap`.
- The transition law follows from `F.equivariant` and equivariance of $\psi$.

## Full and faithful

Fix modules $P$ and $Q$ and a chart of $F(P)$ with algebra $A$. The identity of
$F(P)$ gives a solution $b$ on $P$.

**Fullness.** An isomorphism of torsors $\varphi : F(P) \to F(Q)$ gives a solution $d$
on $Q$. `RecognitionStatement` provides $e : P \cong Q$ with $\mathrm{mapFrame}\,e
\circ b = d$. At the tautological $A$-point of the chart, `F.map_point` turns this
into equality of the frames of the two points obtained by composing that point with
$F(e)$ and with $\varphi$. Points are determined by their frames (`F.point` is a
bijection), and the tautological point is an isomorphism. Hence $F(e) = \varphi$.

**Faithfulness.** Suppose $F(e_1) = F(e_2)$, and let $d$ be the solution coming from
$F(e_1)$. Then `F.map_point` shows that both $e_1$ and $e_2$ carry $b$ to $d$. The
uniqueness part of `RecognitionStatement` gives $e_1 = e_2$.

## Essentially surjective

Let $X$ be a torsor with a chart $A$. `CocycleDescentStatement` provides a module $P$
with a solution $b$ of the transition cocycle. Let $q$ be the $A$-point of $F(P)$ whose
frame is $b(\mathrm{id}_A)$, and put $\psi = (\text{chart isomorphism})^{-1} \gg q$.

- Frames of $\psi$: naturality of $b$ and of `F.point` give
  `F.point P (test S) (pt x ≫ ψ) = b x` for every $x : A \to S$.
- Equivariance on affine tests: take a group point $g$ and the point $\mathrm{pt}\,x$,
  and write $g \cdot \mathrm{pt}\,x = \mathrm{pt}\,y$ (`pt_surjective`). Then $g$ is
  the transition from $x$ to $y$. Both $(g \cdot \mathrm{pt}\,x) \gg \psi$ and
  $g \cdot (\mathrm{pt}\,x \gg \psi)$ have frame $b\,y = C(x, y) \cdot b\,x$. Points
  are determined by their frames, so the two points agree.
- Equivariance in general: $\mathrm{GL}_r \times X$ is affine, so
  `equivariant_of_affine` applies.

`isIso_of_equivariant` makes $\psi$ an isomorphism of torsors $X \cong F(P)$. So $X$
lies in the essential image.
