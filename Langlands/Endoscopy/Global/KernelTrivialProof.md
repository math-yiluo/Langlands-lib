# The kernel parameter is trivial on the endoscopic dual group

The module `Langlands.Endoscopy.Global.KernelTrivialProof` proves
`Realization.Auxiliary.KernelTrivialStatement` (module `Langlands.Endoscopy.Global.KernelCharacter`)
as the theorem `Realization.Auxiliary.kernelTrivial`. It reduces the statement to one about
characters of the dual group $\widehat G'$, which the theorem
`Langlands.Group.MatrixGroupCharacter.eq_one_of_trivial_on_centralizer` (module
`Langlands.Group.MatrixGroupCharacter`) supplies. The setting: a realization
`R` of a global endoscopic datum `D` by $G'$, auxiliary data `A` (the central extension
$\widetilde G'\to G'$ by the induced torus $\widetilde C'$ and the L-embedding
$\widetilde\xi' : \mathcal G'\to {}^L\widetilde G'$), and a natural extension
`P : A.KernelProjection` of the map $\widehat{\widetilde G'}\to\widehat{C'}$ dual to the inclusion
$\widetilde C'\to\widetilde G'$. The statement says that $P\circ\widetilde\xi'$ is trivial on the
elements of $\mathcal G'$ over $1\in W$, that is, on $\widehat G'$ = `D.datum.dual`
(Arthur, *A stable trace formula I*, §4, p. 58; Langlands–Shelstad, *On the definition of
transfer factors*, §4.4). It is dual to the triviality of the composite
$\widetilde C'\to\widetilde G'\to G'$.

## The declarations

- `dualAct_one_apply`: the action `dualAct q ρ w` of `w ∈ W` on $\widehat T$ is the identity
  at `w = 1`.
- `kernel_embed_comp_map`: the composite of the kernel embedding
  `A.extension.globalKernel.embed i` with the projection `A.extension.map i` is the trivial
  homomorphism `0`. The projection is an fppf quotient whose scheme-theoretic kernel has the
  same range as the kernel embedding (field `quotient` of the central extension, with
  `kernel_eq`); the universal point of the kernel torus therefore lies in the range of
  `kernelι`, and `mem_range_kernelι_iff` says that it is killed by the projection.
- `mem_group_of_mem_dual`: an element `g ∈ D.datum.dual` gives the element `(g, 1)` of
  $\mathcal G'$ = `D.datum.group` (the definition of `EndoscopicDatum.dual`).
- `dualHom A P : D.datum.dual →* DualTorus F A.Kernel` is $g\mapsto P(\widetilde\xi'(g,1))$, and
  `dualHom_apply` unfolds it. It is multiplicative by the cocycle relation `P.cocycle`, since
  $\widetilde\xi'(g,1)$ lies over $1\in W$ (`embeddingPoint_snd`) and `dualAct` at `1` is the
  identity.
- `continuous_dualHom`: each coordinate $g\mapsto P(\widetilde\xi'(g,1))(y)$ is continuous, from
  `P.continuous` and the continuity of $\widetilde\xi'$ (`A.continuous`).
- `exists_map_embeddingPoint_dualTorus`: there is a choice `b` of a maximal torus $T'$ of $G'$
  such that $P\circ\widetilde\xi'$ is trivial on the image of the dual torus embedding
  `R.dualModel.embed b`.
- `map_embeddingPoint_eq_one_of_dual`: if every continuous character
  $\varphi : \widehat G'\to\mathbb C^\times$ that is trivial on the image of
  `R.dualModel.embed b` is trivial (hypothesis `hdual`, for every choice `b`), then
  $P\circ\widetilde\xi'$ is trivial on the elements of $\mathcal G'$ over $1\in W$.
- `dual_character_trivial` derives that hypothesis from a statement `hlemma` about matrix
  groups: a continuous character of a connected, polynomially defined subgroup $H$ of
  $\mathrm{GL}_n(\mathbb C)$ that is trivial on the elements of $H$ commuting with a
  simultaneously diagonalizable subset $T\subseteq H$ is trivial. It takes
  $H = \widehat G'$ = `R.galoisL.dual`, polynomially defined by `isPolynomiallyDefined_dual` and
  connected by the field `connected` of the matrix L-group, and $T$ the image of
  `R.dualModel.embed b`. The fields of `IsDualEmbedding` give that $T\subseteq H$, that $T$ is
  diagonalized by one matrix `p`, and that the elements of $H$ commuting with $T$ lie in $T$,
  where the character is trivial by assumption. `R.dual_eq` identifies `R.galoisL.dual` with
  `D.datum.dual`.
- `kernelTrivial`: the statement `Realization.Auxiliary.KernelTrivialStatement` itself, for
  every number field `F`. It applies `map_embeddingPoint_eq_one_of_dual`, whose hypothesis
  `hdual` is `dual_character_trivial` with `hlemma` given by
  `Langlands.Group.MatrixGroupCharacter.eq_one_of_trivial_on_centralizer`, which states exactly
  that property of matrix groups.

## The proof of `exists_map_embeddingPoint_dualTorus`

The field `dual` of `Realization.Auxiliary` gives a component index `i`, choices `a` of a
maximal torus $\widetilde T'$ of $\widetilde G'$ and `b` of a maximal torus $T'$ of $G'$, and a
map `f : a.torus ⟶ b.torus` with `f ≫ b.inclusion = a.inclusion ≫ (projection)`, such that
$\widetilde\xi'$ sends `R.dualModel.embed b z` to `(A.dualModel i).embed a` of the pullback of
`z` along `f`. Since $\widetilde G'$ has one component (`subsingleton_index`), `i` is
`A.index`.

The kernel embedding $\widetilde C'\to\widetilde G'$ is central (field `central` of the central
torus), and $\widetilde T'$ is a maximal torus of the connected reductive group $\widetilde G'$,
hence a relative torus that is a closed subgroup and fibrewise maximal
(`IsTorus.relativeTorus`, `IsMaximalTorus.isFibrewiseMaximalTorus`). So the kernel embedding
factors as `k ≫ a.inclusion` with `k = relativeMaximalTorusCentralFactor …`
(`relativeMaximalTorusCentralFactor_comp`). Then
`(k ≫ f) ≫ b.inclusion = (kernel embedding) ≫ (projection) = 0` by
`kernel_embed_comp_map`, and since `b.inclusion` is a closed immersion, hence a monomorphism,
`k ≫ f = 0`.

The field `torus` of `P` computes $P(\widetilde\xi'(\texttt{embed}\ b\ z, 1))$ as `z'` composed
with the cocharacter map of `k`, where `z'` is the pullback of `z` along `f`. Its value at a
cocharacter `y` of $\widetilde C'$ is `z` at `y ≫ k ≫ f` (base changed to $\overline F$), which
is `z 0 = 1` because `k ≫ f = 0` and base change preserves the trivial homomorphism
(`CentralRigidity.baseChange_map_zero`).

## The proof of `map_embeddingPoint_eq_one_of_dual`

An element `x` of $\mathcal G'$ over `1` is `(g, 1)` with `g ∈ D.datum.dual`, so
$P(\widetilde\xi'(x)) = $ `dualHom A P g`. For each cocharacter `y` of $\widetilde C'$, the
evaluation of `dualHom A P` at `y` is a continuous character of $\widehat G'$
(`continuous_dualHom`) that is trivial on the image of `R.dualModel.embed b`
(`exists_map_embeddingPoint_dualTorus`), hence trivial by `hdual`. So `dualHom A P g` is trivial
at every `y`, that is, `dualHom A P g = 1`.
