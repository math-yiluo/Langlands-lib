# Laumon's conductor formulas for the ranks of the Fourier transform

`Langlands.Henniart.Laumon.fourierLocalRank` proves
`Langlands.Henniart.Laumon.FourierLocalRankStatement`, the seven rank identities of Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*,
Publ. Math. IHÉS 65 (1987), Proposition (2.3.1.1), pp. 158–159. For `ψ ≠ 1` and a complex
`K` on the affine line with perverse Weil realization, they are the conductor formula for the
stalk rank at a closed point, formulas (i)–(iii) for the generic rank of the Fourier transform
and the slope parts of its local monodromy at infinity, and the inverse forms (i)'–(iii)'.

## Proof

The proof composes published results. It first obtains the Grothendieck–Ogg–Shafarevich
formula on the affine line (Laumon, Théorème (2.2.1.2), p. 156) and then applies the rank
reduction.

1. **Lattices and their reductions.** `monodromyLatticeEulerCharacteristic`
   ([MonodromyLatticeEulerCharacteristic.md](MonodromyLatticeEulerCharacteristic.md)) states
   that a lisse ℓ-adic sheaf with integral monodromy matrices and the finite-coefficient sheaf
   given by the reduced matrices have equal compactly supported Euler characteristics.
   `latticeReductionModelReduction` turns this into `LatticeReductionModelStatement`, and
   `latticeReductionEulerCharacteristicReduction` (with `finiteLocallyConstantGenericIso`)
   gives `LatticeReductionEulerCharacteristicStatement`: a finite locally constant lattice
   reduction of a lisse ℓ-adic sheaf has the same compactly supported Euler characteristic.

2. **Finite coefficients.** `torsionFinitePushforwardStatement_of_inputs` proves
   `TorsionFinitePushforwardStatement`, the finite direct image step of the
   finite-coefficient formula. Its inputs are `torsionCompactCohomologyFiniteLowerStar`, `torsionGenericRankFiniteLowerStar`,
   `torsionOpenCurveRiemannHurwitz` and the Swan comparison
   `torsionPointSwanFiniteLowerStarReduction torsionGenericModuleFiniteLowerStar
   torsionInducedCompletionSwan`. `cyclicGaloisCoverCompactEulerTwistReduction` transfers twist
   invariance on cyclic Galois covers (`cyclicGaloisCoverLisseTwist`) from ℓ-adic to finite
   coefficients through step 1. `torsionPrimeToCharGaloisCoverReduction`, with
   `galoisCoverInduction` and `galoisCoverBoundaryModule`, proves the formula for sheaves
   trivialized by a Galois cover whose group has order prime to `ℓ`.
   `torsionEulerPoincareFormulaStatement_of_reductionInputs` and
   `torsionEulerPoincareStatement_of_inputs` (with `torsionCompletionSwanIndependence`) then
   give the Euler–Poincaré formula for finite-coefficient sheaves on curves. This follows the
   reductions of M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie
   des variétés abéliennes*, Séminaire Bourbaki 286 (1965), §4.

3. **ℓ-adic coefficients.** `lisseTorsionModelReduction` (with `lisseLatticeReduction`,
   `latticeReductionRank`, `latticeReductionSwan` and step 1) supplies finite-coefficient
   models of lisse ℓ-adic sheaves with the same rank, Swan conductors and Euler characteristic.
   `adicEulerPoincareReduction`, with `localTermsStatement`, `zeroExtensionLocalTerms` and
   `curveLocalizationEulerCharacteristic`, transfers the formula to ℓ-adic complexes on proper
   curves.

4. **The affine line.** `affineLineEulerPoincareReduction`, with `localTermsStatement`,
   `openImmersionSheafSwan` and `infinitySheafSwan`, gives the formula on the affine line by
   extension by zero to the projective line
   ([AffineLineEulerPoincareReduction.md](AffineLineEulerPoincareReduction.md)).

5. **The rank identities.** `fourierLocalRank_of_affineLineEulerPoincare`
   ([FourierLocalRankEulerPoincareReduction.md](FourierLocalRankEulerPoincareReduction.md))
   derives the closed-point conductor formula and (i)–(iii) from the stalk Euler
   characteristic and the slope decomposition at infinity. It derives (i)'–(iii)' by applying
   (i)–(iii) to the Fourier transform and comparing ranks after Weil inversion; the reflection
   accounts for the parameter `−a₁` in (ii)'.
