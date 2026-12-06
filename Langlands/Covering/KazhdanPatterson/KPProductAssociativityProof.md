# Associativity of products of genuine representations

This module proves `KPProductAssociativityStatement` (module `KPProductAssociativityStatement`)
as the theorem `kpProductAssociativity`. This is relation (5.3) in Proposition 5.2(4) of Kaplan,
Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field* (Represent. Theory 27, 2023).

## The statement

Let \(F\) be a non-archimedean local field and \(n\) a natural number with \(n\ne0\) in \(F\) and
a primitive \(n\)-th root of unity in \(F\). Let \(H\) be the norm residue pairing or its inverse,
and let \(G_s\) be the Kazhdan–Patterson cover of \(\mathrm{GL}_s(F)\) with parameter \(c\): the
cocycle `steinbergKPCocycle` with twist \(0\), multiplied by `determinantTwist H c`. Fix a
faithful character \(\varepsilon\) of \(\mu_n(F)\); genuine means that \(\mu_n(F)\) acts through
\(\varepsilon\). Let \(C\) be a nonempty block shape of \(r\) and \(S\) a refinement of each block
\(C_i\) into a nonempty block shape \(S_i\), with flattened shape \(C\flat S\) = `C.flatten S`.
Let \(\varphi_{i,l}\) be irreducible genuine representations of the covers of the refined
blocks and \(X_i\) irreducible genuine representations of the covers \(G_{C_i}\). Let

- \(\tau_{S,i}\) be a metaplectic tensor product of \((\varphi_{i,l})_l\) on the covered Levi of
  \(S_i\), for a character \(\omega_{S,i}\) of the centre of \(G_{C_i}\);
- \(\tau_C\) be a metaplectic tensor product of \((X_i)_i\) on the covered Levi of \(C\), and
  \(\tau_B\) one of the concatenated family \((\varphi_{i,l})_{(i,l)}\) on the covered Levi of
  \(C\flat S\), both for the same character \(\omega\) of the centre of \(G_r\);
- \(I_{S,i}\), \(I_C\) and \(I_B\) be the normalized inductions of \(\tau_{S,i}\) to \(G_{C_i}\)
  and of \(\tau_C\), \(\tau_B\) to \(G_r\).

The statement has three parts. If every \(X_i\) is a subrepresentation of \(I_{S,i}\), then
\(I_C\) is a subrepresentation of \(I_B\). If every \(X_i\) is a quotient of \(I_{S,i}\), then
\(I_C\) is a quotient of \(I_B\). If every \(X_i\) is isomorphic to \(I_{S,i}\), then \(I_C\) is
isomorphic to \(I_B\). Being a subrepresentation (a quotient) means that there is an injective
(a surjective) intertwiner.

## Route

Kaplan, Lapid and Zou derive (5.3) from Corollary 4.11, Proposition 5.1 and induction in stages.
The Lean proof follows the same outline. Write \(M\) for the covered Levi of \(C\) and \(R\) for
the relative normalized induction of \(\tau_B\) from the covered Levi of \(C\flat S\) to \(M\)
(`refinedCoveredInductionFunctor`). Each part is proved in two steps.

1. On \(M\): a nonzero intertwiner \(\tau_C\to R\) (sub case), \(R\to\tau_C\) (quotient case),
   or an equivalence \(\tau_C\simeq R\) (isomorphism case). These come from the modules
   `KPRefinedInductionNonzeroMaps` and `KPRefinedInductionEndCount`, which compare both sides on
   the determinant-power subgroup of \(M\), as Mezo does for metaplectic tensor products
   (Pacific J. Math. 215 (2004)). Since \(\tau_C\) is irreducible, a nonzero intertwiner out of
   it is injective and a nonzero intertwiner into it is surjective.
2. Induction in stages: normalized induction from \(M\) to \(G_r\) carries the map of step 1 to
   a map between \(I_C\) and \(I_B\). Normalized induction is exact, so the map stays injective,
   surjective or bijective.

## Unpulling morphisms

- `unpullbackHom e Φ` (definition) and `unpullbackHom_apply`. For a topological group
  isomorphism \(e:H\simeq G\) and smooth representations \(A\), \(B\) of \(G\), a morphism
  \(\Phi\) between the pullbacks of \(A\) and \(B\) along \(e\) is read as a morphism
  \(A\to B\) with the same underlying map. It pulls \(\Phi\) back along \(e^{-1}\) and composes
  with the isomorphisms `SmoothRep.pullbackSymmIso`.

## Induction in stages

These two results fix a cover \(\sigma\) of \(\mathrm{GL}_r(F)\) with local splitting data
\(D\), \(n\ne0\) in \(F\), a faithful character \(\varepsilon\), a block shape \(B\) of \(r\) and a
refinement \(S\) of \(B\). Let \(\tau\) be a genuine representation of the covered Levi of \(B\)
and \(\tau'\) one of the covered Levi of \(B\flat S\). Write \(R(\tau')\) for the relative
normalized induction of \(\tau'\) to the covered Levi of \(B\).

- `exists_refinedInductionStages_map`. A morphism \(f:\tau\to R(\tau')\) gives a morphism
  \(g\) from the normalized induction of \(\tau\) to that of \(\tau'\). If \(f\) is injective,
  so is \(g\), and if \(f\) is surjective, so is \(g\).
- `exists_refinedInductionStages_map_symm`. The same for a morphism \(f:R(\tau')\to\tau\),
  which gives a morphism from the normalized induction of \(\tau'\) to that of \(\tau\).

Proof. Let \(J_0\) and \(I_0\subseteq J_0\) be the root subsets of the standard Levis of \(B\) and
of \(B\flat S\) (`BlockShape.leviRootSubsetEquiv`, `leviRootSubsetEquiv_flatten_subset`). All
maps are first built between pullbacks to the covered standard Levis `kpStandardLevi`.

- `kpNormalizedInductionShapeIso` identifies the pullback along `kpWholeLeviEquiv` of the
  normalized induction of \(\tau\) (of \(\tau'\)) with the standard-Levi induction
  `kpLeviInduction` from \(J_0\) (from \(I_0\)) to the whole group, applied to the pullback of
  \(\tau\) (of \(\tau'\)) along `kpShapeLeviEquiv`.
- `refinedCoveredInductionKPLeviIso` identifies the pullback of \(R(\tau')\) with the induction
  from \(I_0\) to \(J_0\) of the pullback \(X'\) of \(\tau'\).
- Transitivity of induction (the second part of `kpLeviParabolicStages`) identifies induction
  from \(I_0\) to \(J_0\) followed by induction from \(J_0\) to the whole group with induction
  from \(I_0\) to the whole group.

In the first result, pull \(f\) back and compose with the second identification. This gives
\(f'\) from the pullback of \(\tau\) to the induction of \(X'\) from \(I_0\) to \(J_0\). Then
\(g\) is \(\mathrm{unpullbackHom}\) of the composite of the first identification for \(\tau\),
the induction of \(f'\) from \(J_0\) to the whole group, transitivity, and the inverse of the
first identification for \(\tau'\). The second result composes the same isomorphisms in the
opposite order with \(f'=\) (inverse of the second identification) followed by the pullback of
\(f\). Induction from \(J_0\) to the whole group is exact
(`kpLeviInduction_mapsShortExactIntertwiners`, using continuity of the Levi projection from the
third part of `kpLeviParabolicGeometry`). Hence it preserves injective morphisms
(`ExactSmoothTransport.map_injective`) and surjective morphisms
(`Derivative.LevelCalculus.map_surjective_of_exact`). Isomorphisms are bijective, and
`unpullbackHom` keeps the underlying map.

## The theorem

`kpProductAssociativity : KPProductAssociativityStatement` takes the data of the statement.

1. *Hypotheses on \(H\) and the covers.* \(H\) is skew-symmetric (`hilbertParameter_skew`) and
   its radical is the \(n\)-th powers (`hilbertParameter_radical`). The torus law
   \(G_s(\mathrm{diag}(t),\mathrm{diag}(v))=\) `torusPairing H c t v` is
   `steinbergKPCocycle_diagonal`, transported along `steinbergKPCocycle_eq_twist_zero`. It uses
   that the Steinberg character sends the defect of each simple root to \(H^{-1}\), and the
   skew-symmetry of \(H^{-1}\). Also \(r>0\), because \(C\) is nonempty with positive blocks.
2. *Comparison data with cochain one.* `kpSteinbergBlockMapData` gives comparison data for the
   block Levi cocycles of \(C\), \(C\flat S\) and each \(S_i\) whose comparison cochains are
   identically \(1\). A metaplectic tensor product does not depend on the comparison cochain
   (`isGenuineMetaplecticTensorProduct_iff_of_comparison`), so \(\tau_C\), \(\tau_B\) and the
   \(\tau_{S,i}\) are metaplectic tensor products for these data. For \(\tau_{S,i}\) the family
   is `nestedRankRep C S K H c ε D α i`, where \(\alpha\) is the concatenated family. It equals
   \((\varphi_{i,l})_l\) by `nestedRankRep_heq`, because `finSigmaFinEquiv` is an equivalence.
3. *Central characters.* The centre of \(G_{C_i}\) acts on \(I_{S,i}\) through
   \(\omega_{S,i}\) (`kpNormalizedInduction_hasCentralCharacter`). If every \(X_i\) embeds in
   \(I_{S,i}\) or is a quotient of it, the centre acts on \(X_i\) through \(\omega_{S,i}\) as
   well. Then `refinedPowerCentralCompatible_of_isGenuineMetaplecticTensorProduct`, applied to
   the metaplectic tensor product \(\tau_C\) of the \(X_i\), gives the compatibility
   `RefinedPowerCentralCompatible` of the \(\tau_{S,i}\) with \(\omega\) that the next steps
   need.
4. *Subrepresentations.* Given injective intertwiners \(X_i\to I_{S,i}\),
   `exists_intertwiningMap_refinedInduction_ne_zero_of_injective` gives a nonzero intertwiner
   \(f:\tau_C\to R\). It is injective (`Representation.IsIrreducible.injective_or_eq_zero`,
   since \(\tau_C\) is irreducible), and `exists_refinedInductionStages_map` gives an injective
   intertwiner \(I_C\to I_B\).
5. *Quotients.* Given surjective intertwiners \(I_{S,i}\to X_i\),
   `exists_intertwiningMap_refinedInduction_ne_zero_of_surjective` gives a nonzero intertwiner
   \(f:R\to\tau_C\). It is surjective (`Representation.IsIrreducible.surjective_or_eq_zero`),
   and `exists_refinedInductionStages_map_symm` gives a surjective intertwiner
   \(I_B\to I_C\).
6. *Isomorphisms.* Given isomorphisms \(X_i\cong I_{S,i}\), each \(I_{S,i}\) is irreducible
   (`Clifford.isIrreducible_of_equiv`). The isomorphisms give injective intertwiners
   \(X_i\to I_{S,i}\) and surjective intertwiners \(I_{S,i}\to X_i\), so 4 and 5 give nonzero
   intertwiners \(\tau_C\to R\) and \(R\to\tau_C\). `refinedInductionEquivOfNeZero` makes the
   first an equivalence \(\tau_C\simeq R\); its endomorphism bound uses that the \(I_{S,i}\) are
   irreducible with central characters \(\omega_{S,i}\). `exists_refinedInductionStages_map`
   turns this equivalence into a bijective intertwiner \(I_C\to I_B\), which is an isomorphism
   of genuine representations (`Representation.IntertwiningMap.ofBijective`,
   `SmoothRep.mkIso`, `ObjectProperty.isoMk`).
