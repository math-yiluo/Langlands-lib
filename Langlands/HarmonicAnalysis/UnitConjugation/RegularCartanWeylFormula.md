# Weyl's integration formula for one regular centralizer of a semisimple local algebra

The module `Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanWeylFormula` proves
`lintegral_cartanOrbitalPoint`: let `A` be a finite-dimensional semisimple algebra over a
nonarchimedean local field `F` of characteristic zero, with its module topology (a topological
ring) and Borel structures, and let `x ∈ regularSet F A` with centralizer
`C = Subalgebra.centralizer F {x}` (commutative, hypothesis `hC`) and conjugation centralizer
`H = conjugationCentralizer x`. For a Haar measure `μG` on `Aˣ`, a right invariant Haar measure
`μH` on `H`, a compatible quotient measure `ν` on `LeftQuotient H`, an additive Haar measure
`μC` on `C` and an additive Haar measure `μA` on `A`, there is `0 < c < ∞` such that for every
measurable `f : A → [0, ∞]`

`∫⁻ z, absE (adjointEta F z.2) * f (cartanOrbitalPoint F x hC z) ∂(ν.prod μC) = c * ∫⁻ Y in cartanOrbitalPoint F x hC '' {z | z.2 ∈ regularSet F A}, f Y ∂μA`.

Here `cartanOrbitalPoint F x hC (H g, y) = g⁻¹ y g`
(`Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalMajorant`) and `absE` is the
normalized absolute value of `Langlands.HarmonicAnalysis.LinearHaarScaling`. The image set is the
set of conjugates of the regular elements of `C`.

## Proof

1. Invariance: `μG` is right invariant and `μA` is invariant under conjugation, by
   `pairingUnitHaarUnimodularity` and `pairingHaarPreservation` applied to the invariant trace
   form `traceFormPairing` (`isInvariantPairing_traceFormPairing`).
2. Analytic structures: `F` gets the norm `LocalGalois.localNormedField` and `A` the
   ultrametric algebra norm `BaseChange.finiteAlgebraNormedRing`, both with the given topologies.
3. A unit with the same centralizer: `γ = x + c` for a scalar `c` avoiding the spectrum of `x`
   (`exists_isUnit_add_algebraMap`). Then `C = centralizerAlg F γ` and `H = torusGroup γ`
   (`centralizer_add_algebraMap`, `conjugationCentralizer_eq_centralizer`), and the image of the
   adjoint defect of `γ` is the image of `ad x`, since `γ w γ⁻¹ − w = ad x (w γ⁻¹)` and
   `ad x w = γ (w γ) γ⁻¹ − w γ`.
4. Regular position and dimension: `regularCentralizerStructure` gives that `C` is complementary
   to the image of `ad x`, commutative and reduced. So `γ` is in regular position, `C` has the
   dimension of the rank (`finrank_centralizer_eq_lieAlgebraRank`), and the Weyl index is finite
   (`finiteIndex_torusGroup_cartanNormalizer`).
5. `lintegral_conjOrbitMap_of_eq` gives the formula with weight `transverseWeight` and constant
   `c = index * K`. By `map_linearEquiv_addHaar` the modulus in `transverseWeight_eq_of_scaling`
   is `absE`, and `det_transverseAd_eq_adjointEta` turns the weight into `absE ∘ adjointEta`
   and the transversally regular set into the regular set. The two orbit maps agree.

## Source

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, §1.3, Lemma 1.8
(Weyl's Integration Formula), printed p. 8: `∫ f(X) dX = Σᵢ cᵢ ∫_{hᵢ} |η(Hᵢ)| dHᵢ ∫_{G/Aᵢ} f(x.Hᵢ) dx*`.
This module proves the contribution of a single Cartan subalgebra, with the quotient by the
full centralizer `H` instead of its split component, for the unit group of a semisimple algebra
(products of split and nonsplit simple factors included).
