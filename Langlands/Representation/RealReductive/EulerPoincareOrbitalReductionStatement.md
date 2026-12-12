# Euler–Poincaré orbital integrals from Euler–Poincaré functions and regularized measures

Module: `Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionStatement`,
namespace `Langlands.RealReductive`.

This file states an implication and does not prove it.

## Statement

`EulerPoincareOrbitalReductionStatement R`, for a real reductive group
`R : RealReductiveGroup 𝔸 G` and a measurable structure on `⊤ : Subgroup G` that is Borel
(instance arguments `[MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]`): if

1. `EulerPoincareFunctionReductionStatement R` holds (for that measurable structure): from
   `KFiniteMultiplierStatement R`, `EulerPoincarePrincipleStatement R` and inner type, every
   finite-dimensional `F` and every neighbourhood `W` of `K` give a smooth, compactly supported,
   bi-`K`-finite function `f` with `tsupport f ⊆ W` whose traces on admissible representations
   of finite length are the Euler–Poincaré characteristics `ep(𝔤, K; π ⊗ F)`;
2. `KFiniteMultiplierStatement R` holds (for that measurable structure);
3. `EulerPoincarePrincipleStatement R` holds: the measure
   `h(k) dk = tr F(k) det(1 − Ad(k⁻¹) | 𝔭_ℂ) dk` on `K` has trace `ep(𝔤, K; π ⊗ F)`;
4. `RegularizedMeasureOrbitalStatement R` holds: a test function `f` with the same traces as a
   central `K`-finite measure `φ dk` on `K` has vanishing regular non-elliptic orbital integrals
   and `m · det(1 − Ad(k) | 𝔭) · O_k(f) = φ(k)` at elliptic regular `k ∈ K`;
5. `NonEllipticFixedVectorStatement R` holds: without elliptic regular elements, every `Ad(k)`,
   `k` in the identity component of `K`, fixes a non-zero vector of `𝔭`;
6. `CompactSubgroupConjugateStatement R` holds: compact subgroups of `G` are conjugate into `K`,

then `EulerPoincareOrbitalStatement R` holds.

## Source

Clozel–Labesse 2011 (*Orbital integrals and distributions*), Lemma 3.2 and Proposition 3.3,
for `θ = 1`: the Euler–Poincaré function has the traces of the Euler–Poincaré measure on `K`,
so its orbital integrals are those of that measure, which vanish off the elliptic set and equal
`tr F(γ)`, up to the volume of the centralizer, at elliptic regular `γ`. Inputs 5 and 6 are
facts of structure theory used in that passage: the Euler–Poincaré measure is zero without a
compact Cartan subgroup, and elliptic elements are conjugate into `K`.
