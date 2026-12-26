# The canonical character on the kernel of the auxiliary extension

Module `Langlands.Endoscopy.Global.KernelCharacter`.

Fix auxiliary data `A : R.Auxiliary` for a realization `R` of a global endoscopic datum
`D : S.Datum` (module `Langlands.Endoscopy.Global.Auxiliary`): a central extension
$\widetilde G'\to G'$ whose kernel is an induced torus $\widetilde C'$, and an L-embedding
$\widetilde\xi' : \mathcal G'\to {}^L\widetilde G'$. Arthur (*A stable trace formula I*, §4, p. 58)
attaches to $\widetilde\xi'$ a character $\widetilde\lambda'$ of
$\widetilde C'(\mathbb A)/\widetilde C'(F)$: it is the character dual to the global parameter
$W_F\to\mathcal G'\to{}^L\widetilde G'\to{}^L\widetilde C'$, for any section
$W_F\to\mathcal G'$. The global analogue of Langlands–Shelstad, *On the definition of transfer
factors*, (4.4), gives an extension of $\widetilde\lambda'$ to the inverse image
$\widetilde Z'$ of a central induced torus $Z$ of $G$. The structures `Realization.Auxiliary` and
`Realization.Auxiliary.Central` record $\widetilde\lambda'$ (`kernelCharacter`) and the extension
(`extendedCharacter`) as data. This module states when a character is the canonical one, proves
that it is unique, and proves it exists from named statements.

## Dual tori and the torus correspondence

For a commutative group scheme `T` over `F`, `DualLattice F T` is $X_*(T)$ over $\bar F$ with its
Galois action `dualGalois F T`, and `DualTorus F T` is $\widehat T=\mathrm{Hom}(X_*(T),\mathbb
C^\times)$. `IsContinuousDualCocycle F q T c` says that `c : W → T̂` is a 1-cocycle for the action
through `q : W → Γ` (`TransferFactor.IsDualCocycle`) and is continuous in each coordinate.

`GlobalTorusPairingFamily F W` attaches to every torus `T` and every map `c : W → T̂` a continuous
character of $T(\mathbb A)$. `IsGlobalTorusCorrespondence q pair` lists the properties of the
Langlands correspondence $H^1(W_F,\widehat T)\to\mathrm{Hom}(T(\mathbb A)/T(F),\mathbb C^\times)$
for tori used here (Langlands, *Representations of abelian algebraic groups*; Borel, *Automorphic
L-functions*, §9): `automorphic` (a continuous cocycle gives a character trivial on $T(F)$),
`cohomologous` (a continuous cocycle and its product with a coboundary give the same character)
and `natural` (functoriality for homomorphisms of tori). The module assumes these properties as
hypotheses and constructs no correspondence. The family is indexed by
commutative group schemes for ease of evaluation. Each law requires
`IsTorus` on the groups involved, including both ends of the morphism
in `natural`. For example, the inclusion of the finite subgroup
$\mu_2\subset\mathbb G_m$ is outside this domain. Its map on geometric
cocharacters is zero, so imposing the same naturality law for it and
for the trivial homomorphism would incorrectly force every paired
character of $\mathbb G_m$ to be trivial on adelic signs.

## The map from the L-group to the L-group of a central torus

`IsDualRootHom L a j x u` says that `u : ℂ → GL_n` is a root homomorphism of weight `x` for the
dual torus `j`. `IsSplittingSection dm s` says that the continuous homomorphism
`s : Γ → GL_n` is a section of the matrix L-group `L` of a quasi-split group `G` that preserves a
Γ-splitting of $\widehat G$: for a maximal torus `a` with a base `Δ` of the roots of the dual
torus and root homomorphisms `u x`, conjugation by `s σ` acts on the dual torus by the Galois
action, `σ` permutes `Δ`, and conjugation by `s σ` carries `u x` to `u (σ x)`.

For a central torus `e : T → G`, a `CentralDualProjection q dm e` is the natural extension
${}^LG\to{}^LT$ of the map $\widehat G\to\widehat T$ dual to `e`, on the Weil form
`L.weilPullback q`. It is written as a continuous 1-cocycle `map` with values in $\widehat T$,
so that $x\mapsto(\mathrm{map}(x),w)$ is a homomorphism to $\widehat T\rtimes W$. On the dual torus
of a maximal torus `a` it is dual to the inclusion `k : T → a.torus` (`torus`), and it is trivial
on the Weil form `w ↦ (s (q w), w)` of a splitting section `s` (`natural`).

A matrix L-group, a subgroup of $\mathrm{GL}_n\times\Gamma$, fixes no distinguished section, so the
natural map depends on the section: two sections preserving Γ-splittings differ by conjugation by
an element of $\widehat G$ and by a 1-cocycle of Γ in the centre. Conjugation changes the natural
map by a coboundary, and `IsCanonicalCharacter.of_coboundary` shows that the character does not
change. A central cocycle can change it, so the module keeps the natural map `P` as a parameter.

## The canonical character on the kernel

In the namespace `Realization.Auxiliary`:

- `A.Kernel` is $\widetilde C'$; `A.embeddingPoint x` is $\widetilde\xi'(x)$ as a point of the
  Weil form of ${}^L\widetilde G'$ (`embeddingPoint_mul`, `embeddingPoint_snd`).
- `A.KernelProjection` is the type of natural maps ${}^L\widetilde G'\to{}^L\widetilde C'$ for the
  inclusion of the kernel.
- `A.IsKernelParameter P c` says that $P\circ\widetilde\xi'$ factors through $\mathcal G'\to W$
  as `c`. Since $\mathcal G'\to W$ has a section (`EndoscopicDatum.split`), `c` is the composite
  $W\to\mathcal G'\to{}^L\widetilde G'\to{}^L\widetilde C'$. `IsKernelParameter.unique` proves
  that the parameter is unique. `IsKernelParameter.isContinuousDualCocycle` proves that it is a
  continuous cocycle, by `Setting.Datum.isContinuousDualCocycle_of_factors`: a continuous cocycle
  on $\mathcal G'$ that factors through $W$ gives a continuous cocycle of $W$, evaluated along a
  continuous section.
- `A.IsCanonicalCharacter pair P χ` says that `χ` is given by `pair` on the parameter of `P`.
  `IsCanonicalCharacter.unique` proves uniqueness; `IsCanonicalCharacter.of_coboundary` (from
  `cohomologous`) proves that natural maps differing by the coboundary of $t\in\widehat C'$ give
  the same character.

`Realization.Auxiliary.KernelTrivialStatement` states that $P\circ\widetilde\xi'$ is trivial on
the elements of $\mathcal G'$ over $1\in W$, which form $\widehat G'$ (`EndoscopicDatum.dual_eq`).
This file states it and does not prove it. The argument: a continuous homomorphism from the
connected reductive group $\widehat G'$ to a torus is trivial on the derived group, and
$\widehat G'$ is the product of its derived group and a maximal torus $\widehat T'$. On
$\widehat T'$, the field `dual` of `Realization.Auxiliary` and the field `torus` make the map dual
to the composite $\widetilde C'\to\widetilde T'\to T'$, which is trivial because
$\widetilde C'\to G'$ is trivial.

From it, `exists_kernelParameter` proves that the parameter exists: it is
$w\mapsto P(\widetilde\xi'(s(w)))$ for a section `s`, since every $x\in\mathcal G'$ is $s(w)$
times an element over $1$, and the cocycle relation applies. `exists_canonicalCharacter` adds
`automorphic` and proves that the canonical character exists.

## The canonical extension to the inverse image of a central torus

`Setting.IsStarEmbedding S Z e` says that `e : Z → G*` embeds the central induced torus `Z` of
the K-group in the quasi-split inner form: `e` is central, and every frame of the twist carries
the embedding of `Z` in each component to `e`.

In the namespace `Realization.Auxiliary.Central`, for `C : A.Central Z` (so $\widetilde Z'$ is
`C.torus`):

- `C.TorusProjection` is the type of natural maps
  ${}^L\widetilde G'\to{}^L\widetilde Z'$;
- `C.IsKernelCompatible PZt P` says that `PZt` restricts to `P` along
  $\widetilde C'\to\widetilde Z'$;
- `C.IsDualCompatible PZ`, for a natural map `PZ : ᴸG → ᴸZ` over `e`, says that `PZ` on
  $\widehat G'$ is dual to the embedding `C.embed : Z → G'`, on the dual torus of every maximal
  torus of `G'` that contains `Z`;
- `C.IsExtensionParameter PZt PZ c` says that $PZt\circ\widetilde\xi'$ is the product of `c`
  (through $\mathcal G'\to W$) and the pullback along $\widetilde Z'\to Z$ of `PZ` on
  $\mathcal G'\subset{}^LG$. The quotient of the two maps from $\mathcal G'$ to
  ${}^L\widetilde Z'$ is trivial on $\widehat G'$, so it factors through $W$. On
  $\widetilde C'$, the second factor is trivial because $\widetilde C'\to Z$ is trivial. So `c`
  restricts to the parameter of $\widetilde\lambda'$.
- `C.IsCanonicalExtension pair PZt PZ χ` says that `χ` is given by `pair` on that parameter.
  `IsExtensionParameter.unique` and `IsCanonicalExtension.unique` prove uniqueness.

`Realization.Auxiliary.Central.CanonicalExtensionStatement` states that, for `e` with
`S.IsStarEmbedding Z e`, a torus correspondence `pair`, and natural maps `P`, `PZt`, `PZ` with
`C.IsKernelCompatible PZt P` and `C.IsDualCompatible PZ`, a canonical extension exists and
restricts on $\widetilde C'(\mathbb A)$ to every canonical character for `P`. This file states it
and does not prove it. The argument follows the one for the kernel. On a maximal torus
$\widehat T'$ of $\widehat G'$, the field `dual` of `Realization.Auxiliary` and the fibre product
`Central.preimage` make $PZt\circ\widetilde\xi'$ dual to $\widetilde Z'\to Z\to T'$. By
`IsDualCompatible`, this equals the pullback of `PZ`. So the quotient is trivial on
$\widehat G'$, and the parameter exists. Its restriction to $\widetilde C'$ is the kernel
parameter, by `IsKernelCompatible`. The triviality of $\widetilde C'\to Z$ and `natural` then
give the restriction of the characters.

Once the extension $\widetilde\eta'$ exists, Arthur's character on $\widetilde Z'$ is
$\widetilde\zeta'=\widetilde\eta'\cdot(\zeta\circ p)$; `Central.IsTargetCharacter`
(module `Langlands.Endoscopy.Global.Auxiliary`) records this relation for the extension stored in
`Central.extendedCharacter`.
