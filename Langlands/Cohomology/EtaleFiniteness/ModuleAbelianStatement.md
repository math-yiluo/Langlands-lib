# Comparison of module and abelian étale cohomology

The Stacks Project, *Cohomology on Sites*, Lemma 21.12.4 (Tag 03FD),
identifies the cohomology of a module over a sheaf of rings \(\mathcal O\)
computed in \(\operatorname{Mod}(\mathcal O)\) with the cohomology of its
underlying abelian sheaf. It treats global sections and sections over each
object of an arbitrary site. Registered source
`stacks-03FD-cohomology-of-modules-html-2026-11-30`, HTML SHA-256
`d09c7377786f5e18a53d54a9a85cf9c667cb7759a65536ce19f28cb3d476e24a`.
[Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD).

`Langlands.Cohomology.EtaleModuleAbelianCohomologyStatement` specializes
the global comparison to the small étale site of a quasi-compact
quasi-separated scheme `X : Scheme.{u}`. The scheme hypotheses allow the
Čech acyclicity argument using finite affine étale covering families. The
sheaf of rings is the constant sheaf attached to a commutative ring
`R : Type u`. On the module side, `EtaleDerivedSections.cohomology X R q`
is the degree-`q` right derived functor of global sections in
`Sheaf X.smallEtaleTopology (ModuleCat.{u} R)`, evaluated at `T`.

On the abelian side, `Sheaf.H G q` is the degree-`q` Ext group from the
constant sheaf of `ULift ℤ` to `G` in
`Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}`. Tag 03FD compares the
two cohomologies within a fixed coefficient universe. The Lean proposition
also compares across universes by lifting the underlying abelian-group
values from `Type u` to `Type (u + 1)`. The import
`WeilConjectures.AlgebraicGeometry.Sites.Kummer` brings in the `HasExt`
instance used by the package's étale cohomology results.

For the universe comparison,
`AlgebraicGeometry.Scheme.exists_etale_ulift_injectiveResolution` in that
package lifts an abelian injective resolution and identifies its evaluation
complexes with the lifts of the original complexes. Evaluation at the
terminal étale object computes global sections, and the lift preserves
homology.

The site has objects in `Type (u + 1)`. With these imports, Lean cannot
synthesize the `HasSheafCompose` instance that `sheafCompose` requires for
`forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}` on this site. The proposition
quantifies over an abelian sheaf `G` with a presheaf isomorphism
`G.obj ≅ T.obj ⋙ forget₂ ⋙ AddCommGrpCat.uliftFunctor`. Such a `G` exists
because a module sheaf's compatible families of elements glue uniquely,
and forgetting scalars and lifting values preserve these families and
their gluings. The resulting presheaf therefore satisfies the abelian
sheaf condition. For every such `G` and each `q : ℕ`, the conclusion is
`Nonempty` of an additive equivalence between the two cohomology groups.
