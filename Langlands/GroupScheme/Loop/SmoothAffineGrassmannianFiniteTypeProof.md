# The affine Grassmannian of a smooth affine group over a field is of ind-finite type

Module `Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteTypeProof`.

## Result

`Langlands.GroupScheme.Loop.smoothAffineGrassmannianFiniteType` proves
`Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteTypeStatement` (module
`Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteType`).
Let $k$ be a field and $J$ a smooth affine group scheme over $\operatorname{Spec} k[[t]]$.
For each commutative $k$-algebra $A$, the functor $\operatorname{Gr}_J$ classifies
$J$-torsors on $\operatorname{Spec} A[[t]]$ with a section on the punctured disc,
up to isomorphism. It has a sequential presentation by schemes of finite type over
$k$ with closed immersions as transitions. The stage maps on $A$-points are
injective and their images exhaust $\operatorname{Gr}_J(A)$.

The reduction by an immersion follows Pappas and Rapoport, *Twisted loop groups and
their affine flag varieties*, Adv. Math. 219 (2008), Proposition 1.3(b), p. 125, and
the proof of Theorem 1.4, pp. 125–126. They use the fpqc quotient of loop groups.
The Lean proof works directly with framed torsors, as in the local Picard functor
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, pp. 41–42.

## Proof

1. `Langlands.GroupScheme.Loop.smoothAffineLinearImmersion` (which proves
   `Langlands.GroupScheme.Loop.SmoothAffineLinearImmersionStatement`) gives `r` and an immersion on
   affine tests `α : Gr_J ⟶ Gr_{GL_r}` of affine Grassmannians on `k`-algebras.
2. `Langlands.GroupScheme.Loop.glGrassmannianProjective` (which proves
   `Langlands.GroupScheme.Loop.GLGrassmannianProjectiveStatement`) gives a projective presentation
   `P` of the affine Grassmannian of `GL_r` over `k[[t]]`.
   `Langlands.IndSchemePresentation.Projective.finiteType` shows that `P` is of finite type.
3. Since the field $k$ is Noetherian,
   `Langlands.IndSchemePresentation.immersionSubfunctorStatement` applies to `α` and `P`.
   It gives a presentation `P'` of $\operatorname{Gr}_J$ by locally closed subschemes
   of the stages of `P`. The transition maps in `P'` are closed immersions by the
   `closed` field of `IndSchemePresentation`. The last conjunct of the result gives
   `P'.FiniteType`, so each stage is locally of finite type and quasi-compact over $k$.
