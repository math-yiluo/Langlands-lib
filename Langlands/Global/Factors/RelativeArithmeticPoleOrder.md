# Pole orders at `s = 0` of arithmetic pair L-factors of unitary Weil classes

Module `Langlands.Global.Factors.RelativeArithmeticPoleOrder`.
The arithmetic pole formula used for the certified pole comparisons of
`Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisons`. It uses the module
`Langlands.Global.Factors.RelativePairLFactorExact`.

## Provenance

Henniart (2000), *Une preuve simple des conjectures de Langlands pour GL(n) sur un
corps p-adique*, Invent. Math. 139, proof of Lemme 2.8, printed p.448 (PDF p.10),
registered `henniart-2000-simple-proof`. There `S` and `S'` are irreducible unitary
representations of the global Weil group, from the pairs `(S, Π)` of §2.5 (printed
pp.445–446, PDF pp.7–8). The irreducibility is global. The classes `σ`, `σ'` in
Henniart's proof are those of the local restrictions `S_0`, `S'_0`, which are
semisimple but need not be irreducible. Henniart observes that, since `S_0` and `S'_0`
are semisimple, the intertwining pairing `⟨σ, σ'⟩_G` is the order of the pole at
`s = 0` of `L(σ ⊗ σ'^∨, s)`.

This module proves that fact for the Library's arithmetic pair L-factor
`det(1 - Φ X | (V_A ⊗ V_B)^I)^(-1)`. It first computes the pole order for irreducible
unitary representatives `A`, `B` of the local unitary Weil basis classes, by the
standard argument:

1. Geometric Frobenius preserves an invariant positive form on the inertia
   invariants of `A ⊗ B` (`isUnitary_inertiaKernelRepresentation`,
   `tensor_isUnitary`). For such an operator the generalized eigenspace for `1` is
   the eigenspace: if `w = Tv - v` and `Tw = w`, then `⟨w, w⟩ = 0`. So the
   multiplicity of the root `1` of `det(1 - X T)` is `dim ker(T - 1)`.
2. A vector fixed by inertia and by Frobenius is fixed by the whole Weil group, since
   `W = I · Φ^ℤ` via the degree map.
3. `(A ⊗ B)^W ≅ Hom_W(A^∨, B)`, which by Schur's lemma has dimension `[A^∨ ≅ B]`.

The result then extends to classes by bilinearity. On unitary virtual classes, the
order at `X = 1` of the pair L-factor and the coefficient pairing are both ℤ-bilinear,
and the unitary basis is orthonormal for the pairing. So the formula on basis classes
gives the formula for every unitary virtual class. This includes the classes of
semisimple unitary restrictions such as Henniart's `S_0`, `S'_0`. The rest is derived
bookkeeping.

## Content (namespace `Langlands.Global.PoleComparison`)

- `rootMultiplicity_one_reverse`: reversing a polynomial preserves the multiplicity of
  the root `1`. Uses `reverse_mul_of_domain`, `reverse(X - 1) = -(X - 1)` and
  `eval₂_reverse_eq_zero_iff`.
- `maxGenEigenspace_one_eq_eigenspace`: step 1 for operators preserving an
  `InnerProductSpace.Core`.
- `rootMultiplicity_one_eulerPolynomial_of_preserves_positive_form`: with Mathlib's
  `LinearMap.finrank_maxGenEigenspace_eq`, `rootMultiplicity 1 (det(1 - X T))` is
  `finrank (eigenspace T 1)`.
- `finrank_intertwiningMap_eq`: Schur's lemma in dimension form, from Mathlib's
  `Representation.IsIrreducible.finrank_intertwiningMap_self` and
  `bijective_or_eq_zero`.
- `fixed_of_inertia_of_frobenius`: step 2, using `localDegreeInt` and
  `localGeometricFrobenius_degree` as in the Library's `LowerRankWeilFactor`.
- `zeroMonodromyPair`, `zeroMonodromyPair_monodromy`, `toInertiaKernel`,
  `eigenspaceKernelOperatorEquiv`: the Frobenius-fixed vectors of the inertia-fixed
  monodromy kernel of `zm(A) ⊗ zm(B)` are exactly the Weil-group invariants of
  `A ⊗ B`.
- `invariantsEquivOfEquiv`: equivalent representations have equivalent invariants.
- `rootMultiplicity_one_eulerPolynomial_zeroMonodromyPair`: for irreducible unitary
  `A`, `B`, `rootMultiplicity 1` of the Euler polynomial of `zm(A) ⊗ zm(B)` is
  `[A^∨ ≅ B]`. Steps 1–3, with `A ⊗ B ≅ Hom(A^∨, B)` (`dualDualEquiv`, Mathlib's
  `Representation.Equiv.dualTensorHom`) and Mathlib's
  `invariantsEquivIntertwiningMap`.
- `weil_underlyingClass_injective`, `eq_unitaryDualBasisEquiv_iff`: a unitary Weil
  basis class is determined by its isomorphism class.
- `orderAtOneInt_arithmeticPairLFactor_unitaryBasisPairClass`: for unitary basis
  classes `a`, `b`, the order at `X = 1` of `L(s, a ⊗ b)` is `-[a = b^∨]`.
- `orderAtOneInt_unitaryPairLFactor`: for unitary virtual classes `x`, `y`, the order
  at `X = 1` of `unitaryPairLFactor x y` is `-⟨x, y^∨⟩`. Both sides are ℤ-bilinear,
  through `unitaryPairLFactor_eq_exact` and `exactPairLFactorHom`
  (`RelativePairLFactorExact`),
  and they agree on basis classes.
