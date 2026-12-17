# The affine Grassmannian of a smooth affine group over a field

`Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteTypeStatement` is a
proposition at universe `u`. This file states it and does not prove it.

It quantifies over a field $k$ and a group scheme $J$ over
$\operatorname{Spec} k[[t]]$ whose structure morphism is smooth and affine
(`Smooth J.X.hom`, `IsAffineHom J.X.hom`). It asserts that the functor
`grassmannian (k := CommRingCat.of k) J` on commutative $k$-algebras has some
presentation `P : Langlands.IndSchemePresentation` with `P.FiniteType`. This
functor sends $A$ to the isomorphism classes of $J$-torsors on
$\operatorname{Spec} A[[t]]$ with a section over the punctured disc. The
presentation consists of schemes $X_0 \to X_1 \to \cdots$ over
$\operatorname{Spec} k$ with closed immersions as transitions. Every stage is
locally of finite type and quasi-compact over $k$. The stages are given with
compatible natural injections of their $A$-points into the functor, and every
$A$-point of the functor lies in the image of some stage. In other words, the
affine Grassmannian of $J$ is an ind-scheme of ind-finite type over $k$.

The proposition only asserts that some such presentation exists.

## Mathematical origin

Pappas and Rapoport, *Twisted loop groups and their affine flag varieties*,
Adv. Math. 219 (2008), Theorem 1.4, pp. 125–126, prove that the affine
Grassmannian of a smooth affine group scheme over $k[[t]]$ is representable
by an ind-scheme of ind-finite type over $k$. Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §3.3, pp. 41–42, applies
this after base change to an algebraic closure of the finite base field. There
the group is the smooth commutative centralizer model $J_a$ over the
completed local ring, and the functor is the local Picard functor.
`Langlands.Ngo.SmoothAffineGrassmannianIndFiniteTypeStatement` is the variant
for a finite field and a finite residue extension.

The proposition follows from three statements in the Library:

- `Langlands.GroupScheme.Loop.SmoothAffineLinearImmersionStatement` gives an
  immersion on affine tests from the affine Grassmannian of $J$ into that of
  some $\mathrm{GL}_r$ over $k[[t]]$.
- `Langlands.GroupScheme.Loop.GLGrassmannianProjectiveStatement` gives a
  presentation of the latter with projective stages, which are of finite type.
- `Langlands.IndSchemePresentation.ImmersionSubfunctorStatement` restricts
  that presentation along the immersion to a finite type presentation of the
  source.

The affine Grassmannian `grassmannian` classifies torsors on the disc with a
section over the punctured disc on all commutative $k$-algebras. Pappas and
Rapoport define it as the fpqc quotient of loop groups. The two agree for
smooth groups, but the proposition is about the torsor functor.
