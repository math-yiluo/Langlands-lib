# Jacquet nonvanishing for split types of level `(x, 0)`, `x > 0`

Module `Langlands.BushnellKutzko.SplitTypeJacquet.PositiveCase`. The space is `V = F^n` and
`GL_n(F)` is identified with `Aut_F(V)`.

- `positiveZeroSplitType_jacquet`: assume `SimpleCharacterTransferStatement`,
  `HeisenbergRepresentationStatement`, `MaximalOrderBetaExtensionStatement`,
  `BetaExtensionDeterminantComparisonStatement`, `NestedBetaExtensionInductionStatement` and
  `NestedBetaExtensionTransferStatement`, at the universes written in the Lean statement.
  Let `0 < n`, let `π` be an admissible smooth complex representation of `GL_n(F)`, and let
  `ρ` be a smooth representation of a subgroup `K` of `GL_n(F)` whose transport to
  `Aut_F(V)` satisfies `IsPositiveZeroSplitType ψ x`. If `π` contains `ρ` (`ContainsType`),
  then `HasProperJacquetModule π` holds: there are a proper block shape `B` and
  `g ∈ GL_n(F)` such that the coinvariants of `π` under the conjugate by `g` of the
  unipotent radical of the standard parabolic of `B` are nonzero.

## Proof

`IsPositiveZeroSplitType` provides a simple stratum `S = [𝔄, s, 0, β]`, a simple character
`θ_S` of `H¹(β, 𝔄)`, its Heisenberg representation `η_S`, a `β`-extension `κ_S`, a
representation `ξ_S` of `J(β, 𝔄)` trivial on `J¹(β, 𝔄)`, and cuspidal layer data `a` on the
chain of `𝔄` over the integers of `E = F[β]`, with two layers of different factor classes
and with `ξ_S | U(𝔅)` equivalent to `a.inflation`; the pair `(K, ρ)` is isomorphic to
`(J(β, 𝔄), κ_S ⊗ ξ_S)`. By `exists_aut_intertwiner_of_containsType` there is a nonzero
`J(β, 𝔄)`-map from `κ_S ⊗ ξ_S` to `π`.

1. Reordering. `exists_reorderedLayerData_separated` gives a permutation `σ` of the layers
   and a cut `0 < j < e` such that, on the chain `R = reorderedTypeChain` with the data
   `a_R = reorderedLayerData`, no layer before `j` has the factor class of a layer from `j`
   on.
2. Three strata with the same `β`. Let `M = commonCoarsening`, a chain of relative period one
   whose lattices are lattices of both `S` and `R`. By `exists_depthZeroStratumChoice` of the
   module `ReorderedStrata`, `β` defines simple strata of second index zero on `M` and on
   `R`, with defining sequences. `exists_heisenberg_of_depthZeroTransfer` of the module
   `CompatibleExtensions` gives simple characters `θ_M`, `θ_R` with `θ_M` agreeing with
   `θ_S` and with `θ_R` on the intersections of their groups, and Heisenberg representations
   `η_M`, `η_R`. Since the period of `M` is `e(E|F)`
   (`period_eq_ramification_mul_centralizerPeriod`), `MaximalOrderBetaExtensionStatement`
   gives a `β`-extension `κ_M` of `η_M`.
3. From `S` to `M`. `exists_parabolicIntertwiner_of_fine` gives a character `χ` of the
   multiplicative group of the residue field of `E` such that `κ_M' = (χ ∘ δ_M) κ_M` is a
   `β`-extension of `η_M` and `Hom_P(κ_M' ⊗ ξ_P, π) ≠ 0`, where `P = U(𝔅) J¹(β, 𝔄_M)`,
   `δ_M` is the determinant of `maximalJReduction`, a residue determinant by
   `maximalJReduction_isResidueDeterminant`, and `ξ_P` is the inflation to `P` of the
   cuspidal representation of the Levi quotient given by `a`.
4. Reordering in the maximal quotient. `reorderedLayerData_labels` says that `a` and `a_R`
   have the same multiset of cuspidal labels. `π` is admissible, so
   `exists_fineParabolicIntertwiner_of_labels_eq` gives
   `Hom_{P_R}(κ_M' ⊗ ξ_{P_R}, π) ≠ 0` for `P_R = U(𝔅_R) J¹(β, 𝔄_M)` and the inflation
   `ξ_{P_R}` given by `a_R`.
5. From `M` to `R`. `exists_fineIntertwiner_of_parabolic` gives a `β`-extension `κ_R` of
   `η_R` and a representation `ξ_R` of `J(β, 𝔄_R)`, trivial on `J¹(β, 𝔄_R)` and on a
   congruence subgroup, with `ξ_R | U(𝔅_R)` equivalent to `a_R.inflation`, such that there
   is a nonzero `J(β, 𝔄_R)`-map from `κ_R ⊗ ξ_R` to `π`.
6. The cut. `jacquet_of_separatedFactors`, with `betaExtensionTwist`, applies to
   `κ_R ⊗ ξ_R`, `a_R` and the cut `j`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), Theorem (8.3.3), printed p. 291 (PDF p. 303), with proof on printed pp. 291–297, for
a split type of level `(x, 0)`, `x > 0`, Definition (8.1.4), printed p. 267 (PDF p. 279).
The theorem asserts that the Jacquet module `π_U` is nonzero and contains `ϑ_U`, for the
parabolic subgroup `P = MU` attached to the type on p. 290. The statement here is the first
assertion, in the form: the Jacquet module along some conjugate of a proper standard block
parabolic is nonzero. It does not identify the parabolic with `P` and does not describe the
representation of the Levi subgroup. It assumes that `π` is admissible and does not use that
`π` is irreducible.

The hypotheses are the following results of the book: (3.6.1), printed p. 127 (PDF p. 139),
for `SimpleCharacterTransferStatement`; (5.1.1), printed p. 158 (PDF p. 170), for
`HeisenbergRepresentationStatement`; (5.2.2)(i) for a maximal order `𝔅` and (5.2.2)(ii),
printed p. 166 (PDF p. 178), for `MaximalOrderBetaExtensionStatement` and
`BetaExtensionDeterminantComparisonStatement`; (5.2.5), printed p. 169 (PDF p. 181), and
(5.2.7), printed p. 170 (PDF p. 182), for the two nested statements.

The book's proof has the same steps in a different arrangement. It uses (8.3.4), printed
p. 291, to put equal factors in blocks, (8.3.6), printed p. 292 (PDF p. 304); it chooses a
maximal order `𝔅_M ⊇ 𝔅` and an intermediate order `𝔅'` of period two, passes to a cover on
`𝔅'` by (8.3.5), and argues by induction on the number of classes with the Hecke algebra
computation (8.3.9)–(8.3.10), printed pp. 294–295 (PDF pp. 306–307). (8.3.4) is itself
proved from (8.3.5) on printed p. 297 (PDF p. 309). Here steps 3–5 replace (8.3.4) and
(8.3.5): the comparison of (8.3.5), proof printed p. 296 (PDF p. 308), is applied from the
given order up to the maximal order `𝔅_M` and back down to the reordered order, and the
reordering takes place in the finite group `U(𝔅_M)/U¹(𝔅_M)`. Step 6 applies the argument of
(8.3.9)–(8.3.10) directly to the reordered type at a cut separating the classes, without a
cover of period two and without induction, since only nonvanishing is claimed. This
arrangement is internal to the Library.
