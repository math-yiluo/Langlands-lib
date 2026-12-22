# Fixed points on an induced cover

If a cover $\operatorname{Spec} B$ with an action of a group $G$ is a disjoint
union of translates of one piece $\operatorname{Spec} B'$, stable under a
group $H$ mapping to $G$, then the fixed Weil restriction of a split torus
along $B$ (the module `Langlands.GroupScheme.FixedWeil`) agrees with the one
along $B'$. This is the geometric form of Frobenius reciprocity from
`Langlands.GroupScheme.FixedWeil.Induction`. It is how the fixed points along a
cameral cover are computed on one component, or on one sheet of a split
cover, for instance over the formal discs of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §4.8.1.

## Setting

Let $R$ be a commutative ring and $B$, $B'$ commutative $R$-algebras. A group
$G$ acts on $B$ through $\rho$ and on the lattice $X$ through $\tau$, a group
$H$ acts on $B'$ through $\rho'$, and $\iota : H \to G$ is a homomorphism. Let
$\pi : B \to B'$ be an $R$-algebra map with
$\pi\circ\rho(\iota(h)) = \rho'(h)\circ\pi$ (the hypothesis `hπ`). By
definition (`points_eq_fixedHoms`), `FixedWeil.points ρ τ A` is the group
`Induction.fixedHoms` for the action of $G$ on the units of $B\otimes_R A$.

For a family $s : I \to G$, `IsInducedCover ρ π s` says that
$$
B \longrightarrow \prod_{i\in I} B',\qquad b \longmapsto
\bigl(\pi(\rho(s(i)^{-1})\,b)\bigr)_i
$$
is bijective. When $s$ runs over representatives of $G/\iota(H)$, this says
that $\operatorname{Spec} B$ is the disjoint union of the translates
$s(i)\cdot\operatorname{Spec} B'$.

## Results

`coverUnits A` is the map of units induced by $\pi\otimes 1_A$. It
intertwines the two actions on units (`coverUnits_act`, from `cover_act`)
and commutes with changes of test algebra (`cover_naturality`). Composing
equivariant characters with it gives the natural transformation
`restrictCover τ hπ` from `FixedWeil.pointFunctor ρ τ` to
`FixedWeil.pointFunctor ρ' (τ.comp ι)`. Its value is recorded by
`restrictCover_app`.

`IsInducedCover.tensor` shows that for finite $I$ the inducing property
passes to units after any base change: the map
$$
(B\otimes_R A)^\times \longrightarrow \prod_{i\in I}(B'\otimes_R A)^\times,
\qquad m \longmapsto \bigl((\pi\otimes 1)(\rho(s(i)^{-1})\otimes 1)\,m\bigr)_i
$$
is bijective. In the Lean proof, the bijection $B \cong \prod_I B'$ is
tensored with $A$, followed by commutativity of the tensor product and
`Algebra.TensorProduct.piRight`. This gives an $R$-algebra isomorphism
$B\otimes_R A \cong \prod_I (B'\otimes_R A)$ that agrees with the displayed
map on pure tensors. `units_pi_bijective` then identifies the units of a
product with the product of the groups of units.

`restrictCover_bijective` shows that every component of `restrictCover τ hπ`
is bijective when $I$ is finite, every $g \in G$ has the form
$s(i)\,\iota(h)$, and `IsInducedCover ρ π s` holds. The proof applies
`Induction.restrict_bijective`, checking `IsInduced` with
`Induction.isInduced_of_section` and `IsInducedCover.tensor`. The action
axioms on units follow from `Algebra.TensorProduct.map_comp` and
`Algebra.TensorProduct.map_id`.

`inducedIso τ hπ hs hb` is the resulting natural isomorphism
$$
\texttt{pointFunctor}\ \rho\ \tau \;\cong\;
\texttt{pointFunctor}\ \rho'\ (\tau\circ\iota),
$$
and `inducedIso_hom` states that its forward map is `restrictCover τ hπ`.
