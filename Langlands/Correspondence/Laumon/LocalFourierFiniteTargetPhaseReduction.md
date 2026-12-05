# Reduction of the phase \(\mathcal F^{(\infty,0')}\) at the origin of the dual line

`localFourierFiniteTargetPhaseReduction` proves
`LocalFourierFiniteTargetPhaseReductionStatement` of
`LocalFourierFiniteTargetPhaseInputs`. The proposition says that four
statements together imply `LocalFourierFiniteTargetPhaseLiftStatement` of
`LocalFourierFiniteTargetPhaseLift`:

- `FourierFiniteVanishingCyclesStatement` of `FourierFiniteCycles`, the
  vanishing cycles of the transform at a finite target point (Laumon
  1987, Proposition (2.3.2.1) and the exact sequence of (2.3.2), printed
  pp. 159–160);
- `FiniteTargetOriginMonodromyStatement`, the natural identification of
  the monodromy of \((\mathcal H^n M)|_{\eta_0}\) with the nearby stalk
  of \(M|_{S_0}\) at \(\bar s\);
- `LocalFourierInfinityZeroNaturalStalkStatement`, the natural stalk form
  of Lemme (2.4.2.1)(ii), printed p. 162;
- `CurvePerverseInfinityRepresentativeStatement`, the natural
  representative \(K|_{\eta_\infty} \cong (\mathcal H^{-1}K)|_{\eta_\infty}[1]\)
  of a perverse family.

The last three are stated in `LocalFourierFiniteTargetPhaseInputs`, whose
Markdown page describes them. None of the four is proved in this module.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## The conclusion

`LocalFourierFiniteTargetPhaseLiftStatement` takes \(\psi \ne 1\), a
system `S : LocalFourierSystem k` and a functor \(K\) to bounded
constructible complexes on the affine line whose values are perverse and
whose transforms \(K' = \mathcal F_\psi(K X)\) have zero stalk at the
origin of the dual line. Its conclusion is
`IsLocalFourierLisseLift ℓ ψ .infinityZero S I F` for the inputs
\(I : X \mapsto (\mathcal H^{-1}K X)|_{\eta_\infty}\) and
\(F : X \mapsto (\mathcal H^{-1}K')|_{\eta_0}\): the monodromy of
\(F X\) is identified with \(\mathcal F^{(\infty,0')}_\psi(I X)\),
compatibly with the arithmetic actions of `S` and naturally in \(X\)
(Laumon 1987, (2.4.2.1)(ii) with (2.3.2.1)).

## The proof

Fix \(X\) and write \(K' = \mathcal F_\psi(K X)\). The identification at
\(X\) is a composite of four isomorphisms of degree \(-1\) modules.

1. **Monodromy.** `FiniteTargetOriginMonodromyStatement` in degree
   \(-1\) identifies the monodromy of \((\mathcal H^{-1}K')|_{\eta_0}\)
   with the nearby stalk `finiteTargetNearbyStalkCohomology ℓ 0 K' (-1)`,
   compatibly with the canonical action `nearbyCyclesAction` and
   naturally for `finiteTargetNearbyStalkMap`.
2. **Nearby to vanishing.** `finiteFourierTargetSpecialPoint_zero`
   factors the special point \(\bar s\) of the trait \(S_0\) through the
   origin `fourierOrigin k`. Hence the special stalk of \(K'|_{S_0}\)
   vanishes when the stalk of \(K'\) at the origin does
   (`isZero_finiteTargetSpecialStalk_of_isZero_origin`). Then the second
   arrow \(\Psi \to \Phi\) of the specialization triangle is invertible
   at \(\bar s\) (`isIso_finiteTargetPoint_mor₂`, from
   `isIso_pointMap_vanishingTriangle_mor₂`), and
   `finiteTargetNearbyVanishingIso` is the resulting isomorphism of
   degree \(-1\) stalks. It carries the canonical action on nearby cycles
   to the action of any compatible system `T` on the identity chart of the
   trait (`finiteTargetNearbyVanishingIso_equivariant`, from
   `pointStalkCohomologyIsoOfIsIso_equivariant` and
   `nearbyToVanishing_semilinear_of_isAction`). It is natural
   (`finiteTargetNearbyVanishingIso_naturality`): the maps \(\Phi(g)\) of a
   functorial system are the third components of morphisms of
   vanishing-cycles triangles, so they commute with the second arrows
   (`VanishingCyclesMaps.mor₂_comp_map_of_isFunctorial`,
   `pointStalkCohomologyIsoOfIsIso_naturality`).
3. **Restriction.** `FourierFiniteVanishingCyclesStatement` at the point
   \(0\) with values in \(k\) gives systems `S'` on the strict finite
   chart and `T` on the identity chart of the trait, and maps \(t_K\),
   such that `IsFiniteFourierStalkComparison` holds for every input. Its
   third clause makes the restriction
   \(R\Phi_{\bar\eta}(K') \to R\Phi(B_K[1])_{(\infty,\bar s)}\)
   invertible; `finiteFourierOriginRestrictionIso` is degree \(-1\) of
   it. Its fourth and fifth clauses give the equivariance
   (`finiteFourierOriginRestrictionIso_equivariant`) and the naturality
   (`finiteFourierOriginRestrictionIso_naturality`) in degree \(-1\).
4. **Lemme (2.4.2.1)(ii).** `finiteFourierOriginChartStalk_natural`
   applies `LocalFourierInfinityZeroNaturalStalkStatement` for the system
   `S'` to the representatives given by
   `CurvePerverseInfinityRepresentativeStatement`. It identifies degree
   \(-1\) of the stalk at \((\infty,\bar s)\) of the vanishing cycles of
   \(B_{K X}[1]\) with \(\mathcal F^{(\infty,0')}_\psi(I X)\),
   intertwining the action of `S'` with that of `S`, naturally in \(X\);
   the naturality hypothesis of the stalk statement is the naturality of
   the representative.
5. **Assembly.** `isLocalFourierLisseLift_of_stalkIso` turns an
   identification of the monodromy with modules \(N X\), natural for
   maps \(N X \to N Y\), and isomorphisms \(N X \cong
   \mathcal F^{\varphi}_\psi(I X)\) intertwining the actions and the maps
   into a lisse lift. Its identification at \(X\) is the composite built
   with `IsLocalFourierStalkIdentification.trans_iso`, and its
   naturality is the chase used in `IsLocalFourierLisseLift.ofInputIso`.
   The main theorem applies it with \(N X\) the nearby stalk of step 1
   and the composite of the isomorphisms of steps 2–4. The squares of the
   three steps paste by `comm_sq_iso_trans_three`.

## Implementation notes

- The squares of steps 2 and 3 are stated with the isomorphisms
  themselves. `comm_sq_of_eq` replaces each isomorphism by the
  cohomology of its underlying map of stalk coefficient complexes, using
  the equations `pointStalkCohomologyIsoOfIsIso_hom` and
  `finiteFourierOriginRestrictionIso_hom`, instead of rewriting large
  goals with them.
- The lemmas that only move commuting squares through functors
  (`functor_map_comm`, `homologyFunctor_map_comm`,
  `homology_pointComplexMap_comm`) and the triangle lemma
  `VanishingCyclesMaps.mor₂_comp_map_of_isFunctorial` are stated for an
  arbitrary coefficient sheaf `Λ` (and, for the triangle lemma, an
  arbitrary trait map `ι'`). They are then applied to
  `Profinite.padicAlgClRingObj ℓ`.
- `pointComplexCohomologyIso` and `pointComplexMap_comp` are the
  degree-\(n\) isomorphism and the composition law for the stalk
  coefficient complexes of complexes on a point (`pointComplexMap` of
  `FourierFiniteCycles`).

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
  131–210: Proposition (2.3.2.1) and (2.3.2), printed pp. 159–160;
  Lemme (2.4.2.1), printed p. 162.
- P. Deligne, N. Katz, *Groupes de monodromie en géométrie algébrique
  (SGA 7 II)*, Lecture Notes in Math. 340, Springer 1973, Exposé XIII
  (P. Deligne), (1.4.2.2), printed pp. 97–98: the vanishing-cycles
  triangle \(i^*K \to \Psi(K) \to \Phi(K) \to\).
