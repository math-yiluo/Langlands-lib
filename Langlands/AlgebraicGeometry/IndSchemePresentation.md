# Sequential presentations on affine tests

`Langlands.IndSchemePresentation F` specifies an increasing sequence of schemes
$X_n$ over $\operatorname{Spec} k$ with closed immersions $X_n \to X_{n+1}$.
For a commutative $k$-algebra $A$, it gives injections
$X_n(A) \to F(A)$, natural in $A$, compatible with the transitions, and
jointly surjective. Here $X_n(A)$ consists of maps over the base from
$\operatorname{Spec} A$. These conditions express the pointwise filtered
colimit. Indeed two representatives become equal if and only if they have the
same image in $F(A)$, as one sees by taking the larger index and using
injectivity there. The functor can have values in a larger universe than the
test rings, as happens for sets of isomorphism classes of torsors.

`P.FiniteType` requires each structure morphism to be quasi-compact and
locally of finite type. `P.Projective` requires a closed immersion of each
stage into a finite projective space over the base, in the sense of
`AlgebraicGeometry.IsProjectiveMorphism`. `P.dim` is the supremum of the
topological Krull dimensions of the stages, in the extended natural numbers
with a bottom element for the empty scheme. These definitions apply to the
given presentation. They do not assert existence, independence of the
presentation or any sheaf condition on $F$.

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.1, p. 39, describes
the affine Grassmannian by such a sequence of projective schemes. This
formulation uses nonnegative indices and requires the pointwise condition on
all affine tests, including non-Noetherian algebras. It separates the stage
properties so that it also applies to the local Picard functor of §3.3.
