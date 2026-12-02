# Proof of the reduction of strong multiplicity one for a division algebra

The module proves
`Langlands.Shimura.HarrisClozel.divisionStrongMultiplicityOneReduction :
DivisionStrongMultiplicityOneReductionStatement`: strong multiplicity one for
the discrete spectrum of `GL_{r+1}`
(`GeneralLinearDiscreteStrongMultiplicityOneStatement`) and the global
Jacquet–Langlands transfer for the unit group of a central division algebra
(`DivisionGlobalJacquetLanglandsStatement`) imply strong multiplicity one for
that unit group (`DivisionStrongMultiplicityOneStatement`). All three
propositions are stated in the module
`Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneReductionStatement`
and the modules it imports.

The argument is Badulescu's deduction of Theorem 5.1(c) from Theorem 5.1(a)
and strong multiplicity one for `GL_d`. See A. I. Badulescu, *Global
Jacquet–Langlands correspondence, multiplicity one and classification of
automorphic representations*, Invent. Math. 172 (2008), printed p. 418
(PDF p. 36), in the proof of Theorem 5.1 for `n = 1`. The registered source
is `badulescu-2008-global-jl`, whose published PDF has SHA-256
`54d8e6f659cc92b732ebd879bcd347e59d97a520995170b6386a195415fc1b44`.

## Auxiliary results

- `isSimpleRing_of_isUnit` proves simplicity of a nontrivial ring in which
  every nonzero element is a unit. A nonzero two-sided ideal `I` contains a
  nonzero element `x`. Since `x` is a unit, `1 = x⁻¹ x ∈ I` and `I = ⊤`.
- `exists_finrank_eq_succ_sq` proves that a nontrivial finite-dimensional
  central `F`-algebra in which every nonzero element is a unit has dimension
  `(r + 1)²` for some `r`. By `isSimpleRing_of_isUnit` the algebra is central simple, and
  `Langlands.CentralSimple.reducedDegree_pos` and
  `Langlands.CentralSimple.finrank_eq_reducedDegree_mul_self` (module
  `Langlands.Algebra.CentralSimpleScalarExtension`) give a positive reduced
  degree `m` with dimension `m * m`. The proof takes `r = m - 1`.
- `equivOfCompMulEquiv` takes a group isomorphism `φ : M ≃* N` and a
  `Representation.Equiv` between `σ.comp φ` and `σ'.comp φ` to a
  `Representation.Equiv` between `σ` and `σ'`. The same linear equivalence
  intertwines `σ g` and `σ' g` because `g = φ (φ⁻¹ g)`.

## The proof

Let `F`, `A`, `hCST`, `hG`, `T`, `T'` be as in
`DivisionStrongMultiplicityOneStatement`, with a finite set `bad` outside which
finite constituents `τ` of `T` and `τ'` of `T'` at `p` are isomorphic.

1. `exists_finrank_eq_succ_sq` gives `r` with `Module.finrank F A = (r + 1)²`,
   and `isConnectedReductive_generalLinear` (module
   `Langlands.GroupScheme.Reductive.GeneralLinear`) gives the hypothesis `hH`
   for `GL_{r+1}`.
2. `DivisionGlobalJacquetLanglandsStatement` applied to `F`, `A`, `r` gives the
   map `𝒢`. Its first clause gives that `𝒢 T` and `𝒢 T'` are closed
   irreducible, and finite sets `bad_T`, `bad_{T'}` for
   `IsSplitConstituentTransfer`.
3. At a finite place `p` outside `bad ∪ bad_T ∪ bad_{T'}`, take `τ`, `τ'` and
   an isomorphism `τ ≅ τ'` from the hypothesis, and a split chart `s` from
   the transfer for `T`. The transfer for `T` (with `s` and `τ`) and for `T'` (with
   the same `s` and `τ'`) gives finite constituents `σ` of `𝒢 T` and `σ'` of
   `𝒢 T'` at `p` and isomorphisms `σ ∘ φ ≅ τ` and `σ' ∘ φ ≅ τ'`, where
   `φ = divisionSplitChart p s`. Composing, `σ ∘ φ ≅ σ' ∘ φ`, and
   `equivOfCompMulEquiv φ` turns this into `σ ≅ σ'`.
4. So `𝒢 T` and `𝒢 T'` satisfy the hypothesis of
   `GeneralLinearDiscreteStrongMultiplicityOneStatement` with the finite set
   `bad ∪ bad_T ∪ bad_{T'}`, which gives an isometric equivalence
   `𝒢 T ≃ 𝒢 T'`. The second clause of `DivisionGlobalJacquetLanglandsStatement`
   then gives an isometric equivalence `T ≃ T'`.

The module declares a private local instance that the scheme of `GL_{r+1}`
over `F` is affine (`GroupScheme.GeneralLinear.isAffine_groupScheme`), needed
to elaborate `IsFiniteConstituent` for `GL_{r+1}` in the proof.

The theorem has no universe parameters and uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
