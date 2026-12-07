# The finite-chart comparison at the origin of the Fourier transform

Let \(k\) be a finite field, \(\ell\) a prime different from its characteristic, and
\(\psi\) an additive character of \(k\) with values in \(\bar{\mathbb Q}_\ell\). Let \(T_0\)
be the arithmetic origin trait, \(\eta_0=\operatorname{Spec}K\) its generic point
(`puncturedEnd k FourierEnd.zero`, \(K\) = `endField k`), \(\Omega\) = `endGenericClosure k`
its separable closure, and \(\bar\eta\) the geometric generic fibre of the identity chart.
Write \(\mathcal F_\psi\) for `boundedConstructibleArithmeticFourier k ℓ ψ`.

The theorem `fourierOriginFiniteChartComparison` proves
`FourierOriginFiniteChartComparisonStatement`, the finite-chart comparison of Laumon (1987),
Proposition (2.3.2.1) (iii). The system on the finite chart is
`chartConeMaps (ι := endStrictRingHom k) (finiteFourierOriginChart k)`, a system by
`chartConeMaps_isSystem`. For a category \(C\), functors \(K\) to bounded constructible
complexes on the line and \(V\) to `LocalFourierEndLisse k ℓ .zero`, and a natural isomorphism
\(e: V\circ\iota\cong K\circ\mathcal F_\psi\circ\) `originShiftedGenericCone k ℓ`, where
\(\iota\) = `originLisseInput k ℓ` places a lisse sheaf in degree \(0\), the identifications
are `originChartEquiv ℓ ψ K V e`. The theorem does not use the hypothesis that the values of
\(K\) are perverse.

## Definitions

- `originLisseInputHomologyIso k ℓ`: the natural isomorphism from degree \(0\) of
  \(\iota(G)\) to the condensed model of \(G\), the component at \(G\) of
  `DerivedCategory.singleFunctorCompHomologyFunctorIso` in degree \(0\).
- `originTraitRestriction k ℓ`: the derived pullback \(Lb_0^{*}\) along
  `endTraitToChart k FourierEnd.zero`, as a functor of bounded constructible complexes from the
  line to \(T_0\) (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`).
- `originShiftedConeStalkIso k ℓ`: the natural isomorphism from degree \(0\) of the geometric
  generic fibre `traitGenericFibreFunctor` of `originShiftedGenericCone k ℓ` to degree \(-1\)
  of the vanishing stalk `traitVanishingStalkFunctor` of \(Lb_0^{*}\). It composes
  `traitGenericFibreCohomologyShiftIso` with \(a=-1\), \(n=0\), \(n'=-1\), which removes the
  shift \([-1]\) of `originShiftedGenericCone`, with degree \(-1\) of
  `traitGenericConeStalkIso` at `originTraitRestriction`.
- `originChartStalkIso ℓ ψ`: `originShiftedConeStalkIso` at \(\mathcal F_\psi\), followed by
  `originFourierTraitStalkIso ℓ ψ`. Its target is `finiteFourierOriginStalkFunctor ℓ ψ`,
  degree \(-1\) of the vanishing stalk \(R^{-1}\Phi(B_K[1])_{(\infty,\bar s)}\) on the finite
  chart.
- `originInputChartStalkIso ℓ ψ K V e X`: degree \(0\) of `traitGenericFibreFunctor` applied to
  \(e_X\), followed by `originChartStalkIso` at \(K X\). It identifies degree \(0\) of the
  geometric generic fibre of \(\iota(V X)\) with `finiteFourierOriginStalk ℓ ψ (K.obj X)`.
- `originChartEquiv ℓ ψ K V e X`: the \(\bar{\mathbb Q}_\ell\)-linear isomorphism from
  `fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)` to the
  finite-chart stalk, viewed as a \(\bar{\mathbb Q}_\ell\)-vector space by
  `localFourierStalkScalars ℓ`. It is `originGenericMonodromyEquiv` for the complex
  \(\iota(V X)\), the lisse sheaf \(V X\), degree \(0\) and `originLisseInputHomologyIso`,
  followed by the image of `originInputChartStalkIso` under `localFourierStalkScalars`.

## Results

- `originChartStalkIso_hom_comm`: `originChartStalkIso` carries the action of
  \(\sigma\in\operatorname{Gal}(\Omega/K)\) induced by `traitGenericFibreAction` to
  `finiteFourierOriginStalkAction` for `chartConeMaps`. The proof composes the equivariance of
  the three factors: `traitGenericFibreCohomologyShiftIso_hom_comm`,
  `traitGenericConeStalkIso_hom_comm` and `originFourierTraitStalkIso_hom_comm`.
- `originInputChartStalkIso_hom_comm` and `originInputChartStalkIso_naturality`: the same
  equivariance for `originInputChartStalkIso`, from `traitGenericFibreAction_naturality` at
  \(e_X\) and `originChartStalkIso_hom_comm`, and its naturality in \(X\) with respect to `finiteFourierOriginStalkMap`, from the
  naturality of \(e\) and of `originChartStalkIso`.
- `stalkScalarsTrans_comm` (abstract): for linear isomorphisms
  \(E_i: W_i\cong P_i\) and isomorphisms \(I_i: P_i\cong Q_i\), if \(E_2(w_2)=a(E_1(w_1))\)
  and \(a\circ I_2=I_1\circ b\) (diagrammatic order), then the composites
  \(E_i\) followed by \(I_i\) carry \(w_2\) to the image under \(b\) of the image of \(w_1\).
- `IsLocalFourierStalkIdentification.trans_mapIso` (abstract): an identification
  `IsLocalFourierStalkIdentification` for actions \(a\) on \(P\), followed by an isomorphism
  \(I:P\cong Q\) that intertwines \(a\) with actions \(b\) on \(Q\), is an identification for
  \(b\).
- `isLocalFourierStalkIdentification_originChartEquiv`: `originChartEquiv` intertwines the
  monodromy action on the stalk of \(V X\) with `finiteFourierOriginStalkAction`. It applies
  `IsLocalFourierStalkIdentification.trans_mapIso` to
  `isLocalFourierStalkIdentification_originGenericMonodromyEquiv` and
  `originInputChartStalkIso_hom_comm`.
- `originLisseInputHomologyIso_comm` and `originGenericMonodromyEquiv_lisseInput_naturality`:
  the naturality square of `originLisseInputHomologyIso`, and
  `originGenericMonodromyEquiv_naturality` for the maps \(\iota(V g)\) and \(V g\).
- `originChartEquiv_naturality`: `originChartEquiv` carries the stalk map
  `lisseStalkMap` of \(V g\) to the map `finiteFourierOriginStalkMap` induced by \(K g\). It
  applies `stalkScalarsTrans_comm` to the two previous results and
  `originInputChartStalkIso_naturality`.
- `fourierOriginFiniteChartComparison`: the statement, with the system `chartConeMaps` and the
  identifications `originChartEquiv`.

Several steps compare terms that different modules elaborate with different but definitionally
equal instance terms. These steps use `apply_syntactic_congr` (module
`Langlands.Tactic.ApplySyntactic`) or `apply_unchecked` (module `Langlands.Tactic.ApplyUnchecked`).
Both produce ordinary proof terms checked by the kernel.

## Source

Laumon (1987), Proposition (2.3.2.1) (iii), identifies the vanishing cycles at the origin of the
Fourier transform with a vanishing stalk at infinity on a finite chart, by proper base change and
the acyclicity of the affine source. Here the geometric part of this identification is
`originFourierTraitStalkIso` (module `FourierOriginTraitStalk`). This module adds the passage
from the monodromy of the lisse representative to the geometric generic fibre of the
specialization cone (module `OriginGenericMonodromy`) and the shift of the cone.
