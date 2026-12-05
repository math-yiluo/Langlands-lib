# The natural representative at infinity of a perverse family

`curvePerverseInfinityRepresentative` proves
`CurvePerverseInfinityRepresentativeStatement` of
`LocalFourierFiniteTargetPhaseInputs`. Let \(k\) be a finite field,
\(\ell \ne \operatorname{char} k\) a prime and \(K : C \to D^b_c(\mathbb A^1_k)\)
a functor all of whose values have perverse Weil realization. With
\(q\) = `puncturedEndToLine k .infinity` the map of the punctured trait
\(\eta_\infty\) to the line, the statement asks for a natural isomorphism

\[
  L(q)^* K \;\cong\; \bigl((\mathcal H^{-1}K)|_{\eta_\infty}\bigr)[1]
\]

of functors from \(C\) to the derived category of condensed modules on
\(\eta_\infty\). On the right, \((\mathcal H^{-1}K)|_{\eta_\infty}\) is
`lineEndCohomologyFunctor k ℓ .dualInfinity (-1)`, the lisse sheaf is
placed in degree \(0\) by `lisseComplexFunctor` and then shifted by
\([1]\). The punctured trait `puncturedEnd k e` is the same scheme for
every end, and `puncturedEndToLine k .infinity` and
`puncturedEndToLine k .dualInfinity` agree by definition, so the proof works
with `.dualInfinity` throughout.

This is the standard fact that a perverse complex on a smooth curve is, on
its lisse locus, a lisse sheaf placed in degree \(-1\)
(Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), printed p. 102; it is used
by Laumon 1987, (2.4.2) and the proof of (2.3.2.1), printed pp. 160–162),
in the form needed for natural transformations.

## The proof

The module has two lemmas about abstract categories and the instantiation.

1. `nonempty_iso_comp_homologyFunctor_comp_singleFunctor`. Let \(A\) be an
   abelian category and \(P : J \to D(A)\) a functor whose values have
   cohomology only in degree \(n\). By `DerivedCategory.isGE_iff` and
   `DerivedCategory.isLE_iff` each \(P(j)\) is \(\ge n\) and \(\le n\) for the
   canonical t-structure, so `exists_iso_singleFunctor_obj_of_isGE_of_isLE`
   puts it in the essential image of `singleFunctor A n`. That functor is
   fully faithful, so `Functor.essImage.liftFunctor` gives
   \(G : J \to A\) with \(\mathrm{single}_n \circ G \cong P\). Applying
   \(H^n\) and `singleFunctorCompHomologyFunctorIso` gives
   \(G \cong H^n \circ P\), hence
   \(P \cong \mathrm{single}_n \circ H^n \circ P\) naturally.

2. `nonempty_iso_of_concentrated_of_cohomologyIsos` pastes natural
   isomorphisms between abstract functors. If \(P = L\varepsilon \circ
   \iota_1 \circ K\) is concentrated in degree \(n\), its degree-\(n\)
   cohomology is \(u \circ H^n \circ \iota_1 \circ K\) (given
   \(\alpha : u \circ H^n \cong H^n \circ L\varepsilon\)). The functor \(u\)
   is conjugate to \(a\) under equivalences \(E_1, E_2\) (given \(\beta\)), so
   it equals \(E_2 \circ a \circ E_1^{-1}\) by the counit of \(E_2\). The
   composite \(j \circ H\) is \(a \circ E_1^{-1} \circ H^n \circ \iota_1\)
   (given \(\gamma\)), and \(\iota_2 \circ lc\) is
   \(\mathrm{single}_m \circ E_2 \circ j\) (given \(\delta\)). Finally
   `(singleFunctors A₂).shiftIso 1 n m` identifies \([1] \circ \mathrm{single}_m\)
   with \(\mathrm{single}_n\) for \(m = n + 1\). Together with step 1 these give
   \(P \cong [1] \circ \iota_2 \circ lc \circ H \circ K\).

3. `curvePerverseInfinityRepresentative` instantiates step 2 with
   \(n = -1\), \(m = 0\):
   - \(L\varepsilon = L(q)^*\) and \(u = q^*\) on condensed modules, with
     \(\alpha\) = `leftDerivedUpperStarHomologyIso` (derived pullback commutes
     with cohomology sheaves);
   - \(E_1, E_2\) = `adicSheafEquivCondensedMod` on the line and on
     \(\eta_\infty\), and \(a\) the \(\ell\)-adic pullback \(q^*\), with
     \(\beta\) = `upperStarCondensedModInverseIso`;
   - \(H\) = `lineEndCohomologyFunctor k ℓ .dualInfinity (-1)` and \(j\) the
     inclusion of lisse sheaves, with
     \(\gamma\) = `lineEndCohomologyFunctorCompιIso` of
     `InversionTargetEndRestriction`;
   - \(lc\) = `lisseComplexFunctor`, with \(\delta\) =
     `ObjectProperty.liftCompιIso` (a lisse sheaf as a complex is its
     condensed model in degree \(0\)).

   The concentration hypothesis is
   `isZero_homology_genericPullback_of_isCurvePerverse` of
   `FourierGenericConcentration`. Every point of \(\eta_\infty\) maps to the
   generic point of the line (`puncturedEndToLine_base`), and a perverse
   Weil realization has cohomology only in degree \(-1\) on a nonempty open.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
  131–210, (2.3.2.1) and (2.4.2), printed pp. 159–162.
  [numdam](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
- A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*,
  Astérisque 100 (1982), (4.0.1)–(4.0.2), printed p. 102.
