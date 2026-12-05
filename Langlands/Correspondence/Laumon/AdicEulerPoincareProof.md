# The Grothendieck–Ogg–Shafarevich formula for ℓ-adic sheaves and complexes

The module `Langlands.Correspondence.Laumon.AdicEulerPoincareProof`, namespace
`Langlands.Henniart.Laumon`, proves `AdicEulerPoincareStatement` (module
`Langlands.Correspondence.Laumon.EulerPoincare`, see [`EulerPoincare`](EulerPoincare.md)) by the
theorem `adicEulerPoincare`, in the statement's universe `u`.

## The statement

Let `X` be a proper smooth integral curve over a finite field `k`, `ℓ` a prime different from the
characteristic of `k`, and `E = ℚ̄_ℓ`.

1. For a lisse sheaf `F` on a nonempty open `U ⊆ X`,
   `χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, E) − Σ_{z ∉ U} deg z · sw_z(F)`, the sum over the closed
   points outside `U`.
2. For every `K ∈ Dᵇc(X)⟦E⟧`, `χ(X_k̄, K) = r(K) · χ(X_k̄, E) − Σ_z deg z · a_z(K)`, the sum over
   all closed points.

Source: Laumon 1987, Théorème (2.2.1.2), p. 156. The precise Lean definitions of the terms are
explained in [`EulerPoincare`](EulerPoincare.md).

## Proof

`adicEulerPoincare : AdicEulerPoincareStatement.{u}` is a composition of theorems of the
Library, all in universe `u`.

- `adicEulerPoincareReduction` (in
  [`AdicEulerPoincareReduction`](AdicEulerPoincareReduction.md)) proves

  `TorsionEulerPoincareStatement → LocalTermsStatement → ZeroExtensionLocalTermsStatement →
  LisseTorsionModelStatement → CurveLocalizationEulerCharacteristicStatement →
  AdicEulerPoincareStatement`.

  It transfers the formula with finite coefficients to a lisse sheaf through a finite
  coefficient model with the same rank, Swan conductors and compact-support Euler
  characteristic (part 1). It derives part 2 from part 1, applied to the restrictions of the
  cohomology sheaves of `K` to a nonempty open where they are lisse, together with the
  localization formula, the local terms of `K` and of its cohomology sheaves, and the Euler
  characteristic of their extensions by zero. The statements of the five inputs are in
  [`AdicEulerPoincareInputs`](AdicEulerPoincareInputs.md) and [`EulerPoincare`](EulerPoincare.md).
- The formula with finite coefficients `TorsionEulerPoincareStatement` (Raynaud 1965, §3,
  Théorème 1) is `torsionEulerPoincare` (in
  [`TorsionEulerPoincareProof`](TorsionEulerPoincareProof.md)).
- The local terms `LocalTermsStatement` is `localTermsStatement` (in
  [`LocalTermsProof`](LocalTermsProof.md)).
- The local terms of extensions by zero `ZeroExtensionLocalTermsStatement` is
  `zeroExtensionLocalTerms` (in
  [`ZeroExtensionLocalTermsProof`](ZeroExtensionLocalTermsProof.md)).
- The finite coefficient model `LisseTorsionModelStatement` is the local fact `hModel`:
  `lisseTorsionModelReduction` (in
  [`LisseTorsionModelReduction`](LisseTorsionModelReduction.md)) applied to
  - the existence of lattice reductions, `lisseLatticeReduction` (in
    [`LisseLatticeReductionProof`](LisseLatticeReductionProof.md));
  - the equality of ranks, `latticeReductionRank` (in
    [`LatticeReductionRank`](LatticeReductionRank.md));
  - the equality of Swan conductors, `latticeReductionSwan` (in
    [`LatticeReductionSwanProof`](LatticeReductionSwanProof.md));
  - the equality of compact-support Euler characteristics
    `LatticeReductionEulerCharacteristicStatement`, the local fact `hEulerLattice`:
    `latticeReductionEulerCharacteristicReduction` (in
    [`LatticeReductionEulerCharacteristicReduction`](LatticeReductionEulerCharacteristicReduction.md))
    applied to `finiteLocallyConstantGenericIso` (in
    [`FiniteLocallyConstantGenericIsoProof`](FiniteLocallyConstantGenericIsoProof.md)) and to
    `latticeReductionModelReduction` (in
    [`LatticeReductionModelReduction`](LatticeReductionModelReduction.md)) applied to
    `monodromyLatticeEulerCharacteristic` (in
    [`MonodromyLatticeEulerCharacteristic`](MonodromyLatticeEulerCharacteristic.md)). The
    module `Langlands.Correspondence.Laumon.TorsionPrimeToCharGaloisCoverProof` obtains this
    comparison by the same term.
- The localization formula `CurveLocalizationEulerCharacteristicStatement` is
  `curveLocalizationEulerCharacteristic` (in
  [`CurveLocalizationEulerCharacteristicProof`](CurveLocalizationEulerCharacteristicProof.md)).

## Axioms

`#print axioms adicEulerPoincare` in the pinned environment reports only `propext`,
`Classical.choice` and `Quot.sound`.

## Sources

- Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, SHA-256
  `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`: (2.2.1), p. 155;
  Théorème (2.2.1.2), p. 156.
- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286, 1965, §3, Théorème 1, p. 133.
