# One building point for the chart lattices and the full fixer

`Langlands.Endoscopy.Weighted.Facet.facetKPPoint` proves
`FacetKPPointStatement` of [FacetKP](FacetKP.md). Let \(C\) be a chart over
the local field \(F\), normalized by \(w\) and realizing \(t\), and let \(v\)
be a position of \(t\). Assume `WaldspurgerGood N (ringChar k)` and
\(\operatorname{rank}_{\mathbf Z} D.X\le N\). Take any valid Kaletha–Prasad
building assignment with unramified descent for all its data, and any proof
of the apartment axioms for the datum of \(G=C.G\).

The theorem gives `Nonempty (C.KPPoint …)`. A witness consists of an apartment
point \(x\), an element \(g\in G(F)\) and two comparisons at the **same**
point \(y=g\cdot\operatorname{apartmentMap}(x)\) of the reduced building.
For all \(d\in\mathbf Q\) and \(X\in\mathfrak g(F)\),
\[
  C.\mathrm{splitBound}(v,d,X_{F^{\mathrm{sep}}})
  \quad\Longleftrightarrow\quad
  \operatorname{Ad}(g^{-1})X\in\mathfrak g(F)_{x,d}.
\]
The chart fixer is \(G(F)^1\cap\operatorname{Stab}_{G(F)}(y)\), with
\(G(F)^1\) the common norm kernel of the rational characters. This retains
every component satisfying the height condition.

## Proof

The proof supplies all four arguments of
[`facetKPPoint_of_pieces`](FacetKPAssembly.md).

1. [`facetKPLattice`](FacetKPLatticeProof.md) supplies \(x,g\) and the
   lattice comparison. Over a single tame field of rationality of \(C\),
   the descended pinning provides a split maximal torus and the chart
   gives a Galois-fixed point. The point descends by `tameBuildingDescent`.
   With ramification index \(e\), `kpLieTameDescentSplit` compares depth
   \(d\) below with \(ed\) above. Multiplication by a power \(\varpi_F^n\)
   puts the lower depth at \(d+n>0\) and the upper depth at \(ed+en\).
   Periodicity removes both shifts, including when \(d=0\) or \(d<0\).
   The split maximal torus used in this step comes from the chart.
2. [`kpAdjointCompatible`](FacetKPAdjointCompatibleProof.md) identifies
   the translated lattice with the lattice at \(y\). In particular
   \(\operatorname{Ad}(h)\mathfrak g(F)_{y,d}=\mathfrak g(F)_{h y,d}\).
3. [`kpLatticePoint`](FacetKPLatticePoint.md) separates points of the
   reduced building by their rational-depth lattices. Hence \(h\) preserves
   every lattice at \(y\) exactly when \(h y=y\).
4. [`FixesRational.fixesRational`](FacetFixesRationalProof.md) tests
   preservation of the geometric bounds on rational Lie vectors, keeping
   the condition `valuationHeight C.G h = 0`. By
   `FixerTopology.valuationHeight_eq_zero_iff` this condition gives precisely
   \(h\in G(F)^1\). Together the two conditions give membership in
   `compactStabilizer y`.

## Strict lattices and leading terms

For coordinates \(f\), apply `Chart.KPPoint.mem_lattice_iff` and
`mem_strict_iff` from [FacetKPGraded](FacetKPGraded.md) to the witness.
They identify the two coordinate lattices with the translates by \(g\) of
the lattices at \(x\) of depths \(d\) and \(d+\). The range equality for
the leading map follows from `fixedGrade` and `liftGradeStatement` under
the same realization and position assumptions. With this equality,
`gradeEquiv` identifies the common grade additively with
\(\mathfrak g(F)_{x,d}/\mathfrak g(F)_{x,d+}\).
`gradeEquiv_gradeAct`, applied with `kpAdjointCompatible`, carries the
action of \(h\) in the full fixer to the graded adjoint action of
\(g^{-1}hg\).

## Sources

This comparison is a deduction from the four results above. The building
and filtration conventions follow Kaletha and Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Theorem 4.2.15, (7.6.2) on p. 266,
Theorem 12.9.2 on p. 464 and §§13.3.1, 13.3.3–13.3.4 on pp. 470–471.
The positive-depth step uses the split case described in
[FacetKPTameSplitProof](FacetKPTameSplitProof.md). For the scope of
Proposition 12.9.4 at scaled depth, see
[the wild norm-one torus calculation](../../../notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md).
