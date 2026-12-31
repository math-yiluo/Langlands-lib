# Normalizer realizations of cell targets from normalizer representatives

The theorem `Facet.normalizerRealization` proves
`Facet.NormalizerRealizationStatement` from `FacetNormalizerTransfer`.
It constructs a realization by an integral normalizer element and a
parabolic point carrying the original target to the new one. The two
inputs are stated in `FacetCellCoveringReduction`.

## The statements

Over a nonarchimedean local field \(F\), fix inherited realizations
`Y` and `Y₀`, a parabolic
`J : Y.Parabolic T q`, a full fixer `U` of \(v\) (its compact is
\(G_v\)), an inclusion `i : U.Inclusion U₀`, a cell target `c` and a point
\(n\in G(F)\) with `c.Realizes i n`. Write \(K_0\) for
`Y.base.model.integralPoints`.

- `Facet.NormalizerDecompositionStatement` applies to a maximal split
  torus \(S\) of \(G\) whose geometric points lie in the chart torus and
  which satisfies the normalizer clause of `Chart.Special` at \(v_0\).
  Every \(g\in G(F)\) lies in a parabolic cell `J.cell U m`, that is in
  \(Q(F)\,m\,G_v\), of a point \(m\in K_0\) normalizing \(S(F)\).
- `Facet.NormalizerCarryingStatement` says that for such a torus and
  such a point \(m\in K_0\) of the normalizer, there are
  \(m'\in m\,G_v\cap K_0\) and a position \(w'\) fixed by both transports,
  with the admissibility of \(v\) passed to \(w'\) in every depth, such that
  \(m'\) carries \(v\) to \(w'\) in the chart `Y.C` and its image under
  `i.j` carries \(v\) to \(w'\) in the enclosing chart `Y₀.C`
  (`Chart.Carries`).

These are the two halves of the argument of Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst.
Fourier 59 (2009), proof of Lemma 3.11 (p. 1775) with §3.9
(pp. 1773–1774). Every double coset \(Q_d\,g\,G_{d,v}\) meets
\(N_{d,F}\cap K_d\), and its representative \(\mu_F\) moves \(v\) to
\(\mu_R(v)\), inducing the maps of diagram 3.9(4).

## The proof

In `Facet.normalizerRealization_of_normalizer`, `Y.base.special`
(`Chart.Special` at \(v_0\), module `FacetBase`) supplies
a maximal split torus \(S\) in the chart torus together with the
normalizer clause.

1. The decomposition statement, applied to \(g=n\), gives a point
   \(m\in K_0\) normalizing \(S(F)\) with \(n\) in `J.cell U m`.
2. `Facet.normalizerCarryingStatement` from `FacetNormalizerCarrying`,
   applied to \(m\), gives \(m'\) with
   \(m^{-1}m'\in G_v\), a position \(w'\) and the two carrying
   conditions for \(m'\).
3. Inverting \(m^{-1}m'\) gives \(m'^{-1}m\in G_v\). By
   `Inherited.At.motion_coset_iff` in `FacetHeightLaw`, \(m\) therefore
   carries \(v\) to \(w'\) in `Y.C`. The inclusion sends \(m'^{-1}m\)
   into the compact of `U₀` by `i.mem`. Since `rationalPoints.map i.j`
   preserves products and inverses, the same criterion shows that the
   image of \(m\) carries \(v\) to \(w'\) in `Y₀.C`.
4. The cell target \(c'\) has target \(w'\), the two positions and the
   admissibility from step 2, and the grade maps
   `Chart.Carries.gradeMap` of the two carrying conditions of step 3.
   `Chart.Carries.gradedMotion` (module `FacetCellCoveringReduction`) makes
   these carrying conditions graded motions, so `c'.Realizes i m` holds with
   \(m\in K_0\). The torus \(S\) and the normalizer membership of \(m\)
   give `Y.C.NormalizesSplitTorus m`.
5. Since \(n\) lies in `J.cell U m`, the two cells coincide
   (`Inherited.Parabolic.cell_eq_of_mem`, module `FacetCellCovering`).
   With the carrying conditions of \(n\) (from `c.Realizes i n`) and of
   \(m\), `Inherited.Parabolic.cell_eq_iff` turns this equality into a
   Levi point \(l\) and a radical point \(b\) of `J` such that \(lb\)
   carries the target of \(c\) to \(w'\), the target of \(c'\).

Finally, `Facet.normalizerRealization` applies this argument to
`Facet.normalizerDecomposition` from `FacetNormalizerDecompositionProof`,
which supplies the decomposition used in step 1.
