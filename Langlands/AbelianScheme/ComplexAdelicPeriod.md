# Finite-adelic periods of a complex abelian scheme

Fix a complex abelian scheme `A`, a supplied complex exponential
`u : ComplexExponential A`, and a comparison
`h : RationalProfiniteIntegerAdeleComparison` of the rationalized
profinite integers with the finite adeles `𝔸_f` of ℚ. The period lattice
`Λ = u.periodLattice` is the kernel of the exponential in Lie coordinates,
and the diagonal period map `u.periodTateMap` sends `v ∈ Λ` to the coherent
family of torsion points `exp(v / n)`. With these inputs, the full rational
Tate module of `A` is the finite-adelic extension of `Λ`.

`adelicPeriodMap` is the `𝔸_f`-linear extension of `u.periodTateMap`
followed by the canonical inclusion of the integral Tate module into the
rational Tate module. `adelicPeriodEquiv` shows that this map is bijective,
and `adelicPeriodEquiv_tmul` evaluates it on pure tensors:
`a ⊗ v ↦ a • (1 ⊗ periodTateMap(v))`. `adelicRationalPeriodEquiv` gives the
same comparison with source `𝔸_f ⊗_ℚ (ℚ ⊗_ℤ Λ)`.

The proof of bijectivity compares this map with the rationalization of
the integral period equivalence `u.integralPeriodEquiv`. Tensor
associativity and the scalar comparison identify the rationalization of
the integral source with finite-adelic scalars tensored with `Λ`. The two
maps agree on pure tensors because rational and integral scalars act on the
rational Tate module by the previously defined actions. The rational-period
form composes with cancellation of successive scalar extensions over ℚ.

The naturality theorem `ComplexExponentialSystem.adelicPeriodEquiv_naturality`
takes a supplied `ComplexExponentialSystem`, whose compatibility axiom
relates the exponentials of the actual schemes to the differential of every
homomorphism. For a homomorphism `f : A ⟶ B`, it shows that the rational
Tate map of `f` agrees, after the finite-adelic comparisons of `A` and `B`,
with the finite-adelic extension of the restriction of the Lie differential
of `f` to the period lattices. The proof checks this on pure tensors using
the naturality of the diagonal period map and the finite-adelic linearity of
the rational Tate map.

For the identification of the period lattice and integral homology, see
J. S. Milne, *Introduction to Shimura Varieties*, §6, equation (31), printed
p. 317 (PDF p. 329). For the finite-adelic comparison used in the PEL
description, see R. E. Kottwitz, *Points on some Shimura varieties over
finite fields*, §8, printed p. 398 (PDF p. 26). The construction here uses
all positive torsion levels.

- Literature ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
  `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
- Literature ID `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
