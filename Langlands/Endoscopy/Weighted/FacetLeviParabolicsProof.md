# Parabolics of an intermediate Levi with the inherited special compact: proof

The theorem `Langlands.Endoscopy.Weighted.Facet.leviParabolics` proves
`Facet.LeviParabolicsStatement` from `FacetLeviSlice`.

## Setting

Let `Y : Inherited t S W v₀ e P` be an inherited realization. It has the chart
group \(G\) =`Y.C.G`, the Levi \(M\) =`Y.M.G` included by `Y.i`, and the special
compact \(K_G\) =`Y.base.model.integralPoints` of \(G(F)\). By `Y.base.points`, an
element of \(G(F)\) lies in \(K_G\) exactly when it satisfies `Y.C.Fixes v₀`.

Let `J : Y.Parabolic T q`. It gives a rational parabolic \(Q\) of \(G\) with Levi
\(L\) =`J.L.G` (included by `J.l`) and unipotent radical \(U\) =`J.U` (included
by `J.u ≫ J.Q.p`, with rational points `J.unipotent`). The Levi \(M\) lies in
\(L\) through `J.j`, with `J.j ≫ J.l = Y.i` (`J.inclusion`). The integral model
`J.model` of \(L\) has integral points
\(K_L = K_G\cap L(F)\): this is `J.compact`, which says
`J.model.integralPoints = comap l Y.base.model.integralPoints`.

The statement asks for `Nonempty (LocalParabolics J.model J.j)`. That is a
finite list of rational parabolics \(P'\) of \(L\) with Levi \(M\). The list
contains each such parabolic exactly once, up to equality of images, and each one
has the Iwasawa covering \(L(F)=P'(F)\,K_L\).

The hypotheses `WaldspurgerGood N (ringChar k)`, the rank bound
`Module.finrank ℤ D.X ≤ N`, `t.Invariant e`, `t.Position v₀` and the instance
`FiniteDimensional ℝ V` are not used.

## Reduction to `localVertices`

`Inherited.Parabolic.leviParabolics` applies `localVertices` (module
`LocalVerticesProof`) to the reductive group \(L\) (`J.L.redG`), the subgroup \(M\)
included by `J.j`, and the model `J.model`. Only the first part of its conclusion
is used: a `LocalParabolics J.model J.j`. That theorem needs two inputs:

1. one rational parabolic of \(L\) with Levi \(M\);
2. the Iwasawa covering
   `Set.range (rationalPoints.map p') * J.model.integralPoints = Set.univ` for
   every rational parabolic `p' : P' ⟶ J.L.G` with Levi `m : Y.M.G ⟶ P'` and
   `m ≫ p' = J.j`.

These are `Inherited.Parabolic.exists_leviParabolic` and
`Inherited.Parabolic.covering_of_leviParabolic`. The theorem
`Facet.leviParabolics` introduces the binders of the statement and applies
`Inherited.Parabolic.leviParabolics`.

## A parabolic of \(L\) with Levi \(M\)

`exists_leviParabolic`: the first chart `Y.parabolics.chart 0` is a rational
parabolic of \(G\) with Levi \(M\). By
`DynamicLeviConjugacy.exists_cocharacter_parabolic_levi`, there is a cocharacter
\(\tau:\mathbb G_m\to G\) whose dynamic centralizer is the image of `Y.i`. The
image of \(\tau\) lies in its own centralizer (`Dynamic.range_le_centralizer`), so
it lies in \(M\subseteq L\). Then `Dynamic.restrictCocharacter` gives
\(\tau':\mathbb G_m\to L\) with \(\tau'\) followed by `J.l` equal to \(\tau\).
The centralizer of \(\tau'\) in \(L\) is represented by `J.j`. This follows from
`Dynamic.mem_centralizer_comp_iff` and the fact that `J.l` is a monomorphism,
since it is a closed immersion (`J.restricts.closed`). So
`fixedLeviParabolicModel J.L.redG τ'` gives a rational parabolic of \(L\) whose
Levi is `J.j` itself.

## The Iwasawa covering

`covering_of_leviParabolic`: let `p' : P' ⟶ J.L.G` be a rational parabolic of
\(L\) with Levi `m`, where `m ≫ p' = J.j`.

*Cocharacters.* `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi` applied
in \(L\) gives \(\nu:\mathbb G_m\to L\) such that the image of `p'` is
`Dynamic.parabolic ν` and the image of `J.j` is `Dynamic.centralizer ν`.
`Inherited.Parabolic.exists_cocharacter` (module `FacetProjectionProof`) gives
\(\chi:\mathbb G_m\to G\) such that the images of `J.Q.p`, `J.l` and
`J.u ≫ J.Q.p` are `Dynamic.parabolic χ`, `Dynamic.centralizer χ` and
`Dynamic.unipotent χ`. Then `Dynamic.exists_realization_with_nestedDecomposition`
(module `RealizedLeviNesting`) gives \(\psi:\mathbb G_m\to G\) with these
properties:

- `Dynamic.parabolic ψ = extendFromCentralizer χ J.l _ (Dynamic.parabolic ν)`.
  This is the subgroup \(P'U\) of \(Q\).
- `Dynamic.centralizer ψ = (Dynamic.centralizer ν).map J.l`. This is the image of
  `J.j ≫ J.l = Y.i`, so the centralizer of \(\psi\) is represented by `Y.i`.

*The covering in \(G\).* `fixedLeviParabolicModel Y.C.redG ψ` gives a rational
parabolic of \(G\) with Levi `Y.i` whose image is `Dynamic.parabolic ψ`. By
`Y.parabolics.complete`, some chart \(a\) of `Y.parabolics` has the same image.
Its field `covering` gives \(G(F)=P_a(F)\,K_G\).

*Decomposition.* Let \(x\in L(F)\). Write the image of \(x\) in \(G(F)\) as
\(cg\), with \(c\in P_a(F)\) and \(g\in K_G\). Then \(c\) is a rational point of
`Dynamic.parabolic ψ`. By `Dynamic.mem_extendFromCentralizer_rationalPointSubgroup`
(module `LeviParabolicDefinitions`), \(c = y\,u\) with \(y\in P'(F)\) and
\(u\in U(F)\). Put \(z=y^{-1}x\in L(F)\). Then
\(g=c^{-1}x=u^{-1}z\) in \(G(F)\). By `Inherited.Parabolic.unipotent_mul_levi`
(module `FacetCellCovering`), \(u^{-1}z=z\,u'\) for some \(u'\in U(F)\). So
\(z\,u'\in K_G\). By the Levi projection lemma below, \(z\in K_G\), so
\(z\in K_L\) by `J.compact`. Hence \(x=y\,z\in P'(F)\,K_L\).

## Levi projection for the special compact

`Inherited.Parabolic.levi_mem_of_mul_mem`: for \(l\in L(F)\) and \(b\in U(F)\), if
\(lb\in K_G\) then \(l\in K_G\). The proof is the argument of
`Inherited.Parabolic.projects` (module `FacetProjectionProof`). That theorem
proves the same implication for the full fixer of a position; here
`Y.base.points` takes the place of the description of the full fixer.

Let \(\chi\) be the cocharacter from `Inherited.Parabolic.exists_cocharacter`. Let
\(\pi_n\) =`c.weightPart K χ n` be the weight projections of the geometric Lie
algebra for the finite coordinates `c = Lie.finiteCoordinates Y.C.G`, over
\(K=F^{\mathrm{sep}}\). They sum to the identity (`c.sum_weightPart`). For a Levi
point \(l\), \(\pi_n\) commutes with \(\mathrm{Ad}(l)\)
(`c.weightPart_mul_adjoint_of_mem_centralizer` with
`Inherited.Parabolic.map_mem_centralizer`). For a radical point \(u\),
\(\pi_n\,\mathrm{Ad}(u)\,\pi_n=\pi_n\)
(`c.weightPart_mul_adjoint_mul_of_mem_unipotent` with
`Inherited.Parabolic.unipotent_mem`). Hence, by `sum_mul_mul_right_eq`,
\[
\mathrm{Ad}(l)=\sum_n \pi_n\,\mathrm{Ad}(lb)\,\pi_n .
\]
Similarly, by `sum_mul_mul_left_eq`,
\[
\mathrm{Ad}(l^{-1})=\sum_n \pi_n\,\mathrm{Ad}(b^{-1}l^{-1})\,\pi_n ,
\]
where \(b^{-1}l^{-1}=(lb)^{-1}\in K_G\). Each \(\pi_n\) preserves the sets
`Y.C.splitBound v₀ d` (`Inherited.Parabolic.splitBound_weightPart`). Those sets are
closed under addition and contain zero. So `sum_mul_mul_apply_mem` shows that
\(\mathrm{Ad}(l)\) and \(\mathrm{Ad}(l^{-1})\) preserve them. Together these give
the two directions of the preservation condition in `Chart.Fixes`. The
valuation-height condition follows from `valuationHeight_mul` and
`Inherited.Parabolic.valuationHeight_unipotent`, since a radical point has height
zero.
