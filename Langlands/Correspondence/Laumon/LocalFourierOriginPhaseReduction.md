# Proof of the reduction of the finite-origin phase

Module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseReduction`. The theorem
`localFourierOriginPhaseReduction` proves
`Langlands.Henniart.Laumon.LocalFourierOriginPhaseReductionStatement` (module
`LocalFourierOriginPhaseInputs`). The statement says that the following four propositions imply
`LocalFourierOriginPhaseFromVanishingCyclesStatement`:
- `TraitSpecializationTriangleStatement`;
- `InfiniteFourierLisseVanishingStatement`;
- `CurvePerverseOriginGenericConeStatement`;
- `LocalFourierChartFunctorialComparisonStatement`.

## The proof

Fix `k`, `ℓ` and a nontrivial `ψ`.
- `TraitSpecializationTriangleStatement` gives the system `U` on the origin trait.
- `LocalFourierChartFunctorialComparisonStatement` for the phase `(0,∞')` gives `S`, `T` and
  `bc`.

For a perverse `K` the data of `IsLocalFourierOriginPhase` are obtained as follows.
- `h`, `h₀` and the specialization triangle come from `TraitSpecializationTriangleStatement`,
  applied to the origin restriction `K_T`, which is bounded constructible
  (`boundedConstructible_leftDerivedUpperStar_obj_of_scheme`).
- `V` and `c` come from `CurvePerverseOriginGenericConeStatement`.
- `t`, `θ` and the equivariance of every chart comparison come from
  `LocalFourierChartFunctorialComparisonStatement`, with `Y = Dj_! V`.

`isLocalFourierOriginPhase_of_parts` (module `OriginPhaseParts`) assembles
`IsLocalFourierOriginPhase` from these data and two theorems:
- `localFourierOriginPhaseIso_of_inputs` (module `OriginPhaseIso`): the map `d` is an
  isomorphism. It uses the lisse vanishing at infinity and the chart exchange of the constant
  complex `originConstantComplex ℓ K`.
- `localFourierOriginPhaseEquivariant_of_inputs` (module `OriginPhaseEquivariance`): `d` is
  equivariant.

The Markdown pages of these modules explain the two arguments.

## Sources

- The isomorphism part is the argument of Fu's proof of Lemma 4.1 (L. Fu, *A Thom–Sebastiani
  theorem in characteristic p*, Math. Res. Lett. 21 (2014), printed pp. 112–113). Fu pushes the
  specialization triangle `K' → K → j_! RΦ(K)`, whose first term is a constant complex, through
  the Fourier kernel and cancels the vanishing cycles of that first term.
- The cancellation uses the lisse vanishing at infinity for the constant complex. This is
  Laumon's Théorème (1.3.1.2) (G. Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), printed p. 146), in the
  form of his Proposition (2.3.3.1)(i) (printed p. 161). Here it enters as
  `InfiniteFourierLisseVanishingStatement`. The rest of Proposition (2.3.3.1) is the arithmetic
  stationary phase decomposition of the global Fourier stalk. It is not used here.
- Two shift conventions follow Laumon. The shift `[-1]` of the source (the generic cone is
  `V[1]`) and the shift `[2]` on the chart side are those of Lemme (2.4.2.1)(i) (printed p. 162).
  The degree of the local Fourier transform, `H^{-1}` of the shifted stalk or `H^1` of the
  unshifted one, is that of Définition (2.4.2.3) (printed p. 163).
- The equivariance part uses `LocalFourierChartFunctorialComparisonStatement` for the
  specialization quotient. This hypothesis extends the comparison of Lemme (2.4.2.1)(i) from
  source isomorphisms `π^*K ≅ V_![1]` to arbitrary source morphisms. The extension is needed,
  since the specialization quotient need not be an isomorphism: the constant first term of the
  specialization triangle can be nonzero.
