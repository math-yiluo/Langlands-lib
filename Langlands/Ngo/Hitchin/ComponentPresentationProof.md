# The normalized split cameral cover is induced from its marked component: proof

`SplitComponent.componentPresentation` proves
`SplitComponent.ComponentPresentationStatement` (module
`Langlands.Ngo.Hitchin.ComponentPresentation`). Take a marked component
`A : SplitComponent X π F α hπ a t r L` of the normalization $\nu : Z \to \tilde X$ of the
split cameral cover $\tilde X \to X_k$, with $\pi$ flat and the other hypotheses of the
statement. Then for every power series point $b_0 : \operatorname{Spec} k[[t]] \to X_k$,
translates of the pulled back marked component by coset representatives of the stabilizer
`L.2` present $Z \times_{X_k} \operatorname{Spec} k[[t]]$ as a disjoint union.

This is the base change along $b_0$ of the decomposition $Z = \coprod_{g \in G/L_2} g Z_0$
of the normalization into translates of its marked component $Z_0$. Ngô uses this
decomposition in *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §4.8.1. The proof here indexes the translates by the connected components of $Z$
themselves, not by $G/L_2$. Write $G = W \rtimes D$, $d$ for the structure map
`(splitCameralCover X P π a).hom` from $\tilde X$ to $X_k$, and $\rho$ for
`underlyingAction A.τ`, the action of $G$ on $Z$. Composition is written in diagrammatic
order, `f ≫ g`, as in the Lean files.

## Base change of a disjoint open cover

`isIso_sigmaDesc_coverLift_of_openCover` is a general statement about schemes. Let
$p : Z \to Y$ be a morphism and $b_0 : \operatorname{Spec} R \to Y$. Let open immersions
`e i : U i ⟶ Z` have pairwise disjoint images covering $Z$. Suppose that each `g i`
presents $\operatorname{Spec} B'$ as the pullback of `e i ≫ p` along $b_0$, and put
`f i = g i ≫ e i`. Then `Sigma.desc` of the lifts `coverLift p b₀ (f i)` to
$Z \times_Y \operatorname{Spec} R$ is an isomorphism.

By pasting pullback squares (`IsPullback.of_bot`), each lift is the base change of `e i`
along `pullback.fst p b₀`. Hence each lift is an open immersion with image the preimage of
the image of `e i`; this uses `Scheme.Pullback.range_fst` and the surjectivity of an
isomorphism. Preimages of a disjoint cover form a disjoint cover. Mathlib's
`nonempty_isColimit_cofanMk_of` then makes the cofan of the lifts a coproduct, and
`Cofan.nonempty_isColimit_iff_isIso_sigmaDesc` turns this into the claim. The proof takes
this route, through open immersions, because `FinitaryPreExtensive.isIso_sigmaDesc_fst`
asks for an index type in `Type`. Here the index type is
`ConnectedComponents A.Z : Type u`.

## The action permutes components, and the marked point is regular

`mk_translate`: each $\rho(g)$ is a homeomorphism, so it maps points in a common
connected component to points in a common connected component
(`aut_hom_mem_connectedComponent`).

`point_mem_regularOpen`: the mark `A.marked` and the commutative square of
`cameral_isPullback` show that `A.point` maps into the regular open `regularOpen X rs a`.
This uses the hypothesis that the toral coordinate $t$ of the mark lies in `rs`.

`eq_of_comp_ν`: over the regular open, $\nu$ restricts to an isomorphism
(`split_normalization_regular`). So two morphisms $S \to Z$ that agree after $\nu$ and land
over the regular open are equal. The proof lifts them through the restriction of $\nu$
with `isPullback_morphismRestrict`.

## Every component meets the regular open

`exists_regular_mem_component`: every connected component of $Z$ contains a point over the
regular open. The component `part A.point` is integral and maps onto the curve $X_k$
(`A.curve`), so $X_k$ is irreducible. The family $X_k \to \operatorname{Spec} k$ is smooth,
so $X_k$ is locally Noetherian. As $\pi$ is flat, so is $d$. It is locally of finite type
over the locally Noetherian $X_k$, hence locally of finite presentation, so it is
universally open (`UniversallyOpen.of_flat`).

`IsCurveNormalization` gives an open $U'$ of $\tilde X$ whose preimage $\nu^{-1}U'$ is
dense in $Z$ and over which $\nu$ restricts to an isomorphism. A component of $Z$ is open
(`componentOpen`), so it meets $\nu^{-1}U'$. Its part in $\nu^{-1}U'$ maps by the open
immersion `(A.ν ⁻¹ᵁ U').ι ≫ A.ν` and then by the open map $d$ onto a nonempty open subset
of the irreducible space $X_k$. That subset therefore meets the open `regularOpen X rs a`
of $X_k$, which is nonempty since it contains the image of `A.point`.

## Every component is a translate of the marked component

`exists_translate_component`: for every $x \in Z$ there is $g \in G$ with
$\rho(g)(\text{A.point})$ in the connected component of $x$. Take a point $z$ of that
component over the regular open, and a point $z_0$ of `part A.point` with the same image in
$X_k$ (`A.curve` gives surjectivity of `A.projection`). Take a point $w$ of the fibre
product of `A.ν ≫ d` and `A.projection.left` over $(z, z_0)$
(`Scheme.Pullback.exists_preimage_pullback`). The algebraic closure $\Omega$ of its
residue field gives a geometric point of that fibre product. Its two projections are maps
$c : \operatorname{Spec}\Omega \to Z$ through $z$ and
$b : \operatorname{Spec}\Omega \to$ `part A.point`, with the same image in $X_k$.

`MarkedSplitCameralProof.split_torsor` applies to `b ≫ A.toSplit` and `c ≫ A.ν`: these
are two geometric points of $\tilde X$ over the regular open with the same image. It
produces $g \in G$ moving the first to the second. By `A.comm` and `eq_of_comp_ν`,
`c = (b ≫ inclusion A.point) ≫ (A.τ g).asIso.hom.left`. Since $b$ lands in the component of
`A.point`, `mk_translate` puts $\rho(g)(\text{A.point})$ in the component of $c$, which is
that of $z$ and hence of $x$.

## The main proof

Choose, for each connected component $C$ of $Z$, an element $\sigma(C) \in G$ with
$\rho(\sigma(C))(\text{A.point}) \in C$. Such an element exists by
`exists_translate_component`. The index set is `ConnectedComponents A.Z`. It is finite:
$Z$ is compact ($\nu$ is finite and $\tilde X$ is Noetherian,
`QuasiCompact.compactSpace_of_compactSpace`), and its space of components is discrete
because each component is open (`componentOpen`). Then `finite_of_compact_of_discrete`
applies.

*Coset representatives.* For $g \in G$, let $C$ be the component of
$\rho(g)(\text{A.point})$. Then $g = \sigma(C)\cdot(\sigma(C)^{-1} g)$. The second factor
lies in `L.2`, which is `componentStabilizer ρ A.point` by `A.stabilizer`: by
`mk_translate`, $\rho(\sigma(C)^{-1} g)(\text{A.point})$ lies in the component of
$\rho(\sigma(C)^{-1})\rho(\sigma(C))(\text{A.point}) = \text{A.point}$
(`aut_mul_hom_apply`, `aut_inv_hom_apply`).

*Disjoint union.* Put `e C = inclusion A.point ≫ (A.τ (σ C)).asIso.hom.left`, an open
immersion. Its image is exactly the component $C$: one inclusion follows from
`mk_translate`, the other from translating back by $\sigma(C)^{-1}$
(`aut_one_hom_apply`). So the images of the $e_C$ are pairwise disjoint
(`componentOpen_disjoint`) and cover $Z$ (`componentOpen_iSup`). Each `A.τ g` is an
automorphism of `Over.mk (A.ν ≫ d)`, so it commutes with `A.ν ≫ d` (`Over.w`), and
`e C ≫ A.ν ≫ d` is `A.projection.left`. Thus `isPullback_cover A.projection.left b₀` gives
`coverMap A.projection.left b₀` as the required pullback for every $C$. The maps
`discComponentMap A b₀ ≫ (A.τ (σ C)).asIso.hom.left` are
`coverMap A.projection.left b₀ ≫ e C`. Then
`isIso_sigmaDesc_coverLift_of_openCover` gives exactly the isomorphism that
`IsInducedPresentation` asks for.
