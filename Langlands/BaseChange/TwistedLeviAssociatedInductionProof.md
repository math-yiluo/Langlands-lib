# Twisted traces of normalized induction from associated Levi factors: proof

`twistedLeviAssociatedInduction` proves
`TwistedLeviAssociatedInductionStatement.{u', v', z'}` (module
`Langlands.BaseChange.TwistedLeviAssociatedInductionStatement`) with all three
universes free and no further hypothesis.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `E = D.Carrier`
a finite extension of `ℚ_p` (`D : PadicField p`, with topological data `T`), an
`F`-algebra with its module topology, and `σ` an `F`-automorphism of `E` with
`IsCyclicAlgebra σ l`. Let
`B` be a block shape of `n`, so that the Levi product `M_B = ∏ᵢ GL_{Bᵢ}(E)`
carries the entrywise action `leviAut σ`. Let `Q` and `S` be refinements of
`B`, and let `w ∈ blockWeyl B` conjugate the flattened Levi
`M = B.flatten Q` to `N = B.flatten S`, with Levi conjugation
`e = leviConjugation M N w hw : M_M ≃ M_N`. For a finite-length admissible
representation `ρ` of `M_M` on a complex space in `Type z'`, with a twisting
isomorphism `a : ρ ≅ ρ ∘ σ`, put

- `ξ = twist (relativeLeviHalfModulus T B Q) ρ` and
  `ψ = twist (relativeLeviHalfModulus T B S) (ρ ∘ e⁻¹)`;
- `I` and `J` the smooth inductions of `ξ` and `ψ` from the relative
  parabolics `relParabolic E B M` and `relParabolic E B N` of `M_B`.

For any twisting isomorphisms `b` of `ξ` and `c` of `ψ` with the same
underlying linear map as `a`, and for every Haar measure `μ` on `M_B`, the
twisted distributions of `I` and `J` with the induced σ-operators
`relInducedSigmaIntertwiner σ B M ξ b` and `relInducedSigmaIntertwiner σ B N ψ c`
are equal. This is the identity `i_{G N(w)} ∘ w = i_{G M(w)}` of Rogawski's
proof of Lemma 8.2, as an equality of twisted distributions.

## Proof

The theorem applies
`twistedLeviAssociatedInduction_of_localIntegrability` (module
`Langlands.BaseChange.AssociatedLeviInductionFiniteLength`) to
`twistedCharacterLocalIntegrability` (module
`Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof`) in the
universes `{u', v', max v' z'}`. The induced carriers `I` and `J` are spaces of
functions from `M_B`, in `Type (max v' z')`, so local integrability is needed
there. The route through the supporting modules is as follows.

1. **One general linear group.** `associatedInducedTwistedDistribution_eq`
   (module `Langlands.BaseChange.AssociatedInducedTrace`) compares the
   normalized parabolic inductions of a family of irreducible admissible
   σ-pairs on the blocks of a standard Levi of `GL_m(E)` and of its Weyl
   transport. Both inductions have finite length. At every σ-regular point
   the two inductions have the same local twisted character value
   (`exists_associatedInducedRegularValue`, module
   `Langlands.BaseChange.AssociatedInducedRegularValue`): the two applications
   of the twisted induced character formula `twistedInducedCharacterFormula`
   use Levi class systems indexed by the same finite set, and permutation
   conjugation preserves the relative discriminants, the exact block norms and
   the block character values (modules
   `Langlands.BaseChange.AssociatedLeviRegularData` and
   `Langlands.BaseChange.AssociatedLeviTensorData`).
   `twistedDistribution_eq_of_sigmaRegularValues` (module
   `Langlands.BaseChange.TwistedRegularTraceComparison`) turns this pointwise
   equality into equality of distributions. Local integrability gives each
   irreducible twisted distribution a density that is locally constant near
   σ-regular points. Twisted dévissage extends this to finite length, the two
   densities agree on the σ-regular set, and its complement is Haar null.
2. **Irreducible coefficients on the Levi product.**
   `twistedDistribution_associatedInduction_of_irreducible` (module
   `Langlands.BaseChange.AssociatedLeviInducedTrace`) writes
   `w = blockPermOf B τ` (`ProductLeviMinimalIndex.exists_blockPermOf`), where
   `τ i : Equiv.Perm (Fin (B.size i))` permutes the coordinates within the
   `i`-th ambient block of `B`, and `τ i` conjugates `Q i` to `S i`
   (`conjugatesLevi_block_of_blockPermOf`). It writes an irreducible σ-stable
   coefficient `ρ` as a block tensor of σ-stable irreducible factors. Then `a` is a scalar
   times the tensor of block σ-intertwiners, by Schur's lemma.
   `relativeNormalizedInduction_tensor_twisted_of_prod` (module
   `Langlands.BaseChange.RelativeNormalizedTensorTrace`), with the product
   formula `relativeLeviHalfModulus_eq_prod_ofInstances` for the relative half
   moduli, identifies each side
   with the external tensor over the blocks of `B` of normalized inductions on
   one general linear group. Step 1 on each block and the product formula for
   twisted traces of external tensors then give the equality.
3. **Finite length.** In `twistedLeviAssociatedInduction_of_localIntegrability`,
   both induced twisted distributions factor through the coefficient's twisted
   distribution by fixed linear maps on tests: the transfer maps of
   `twistedLeviInductionTransfer`, multiplication by the relative half moduli,
   and pullback along the Levi conjugation. The distributions on which the
   two composites agree form a subspace. It contains the twisted distribution
   of every irreducible admissible subquotient with every twisting isomorphism,
   by step 2, and so contains that of `(ρ, a)` by the dévissage theorem
   `twistedDistribution_mem_of_finiteLength`.

## Sources

- J. D. Rogawski, *Trace Paley-Wiener theorem in the twisted case*,
  Transactions of the American Mathematical Society 309 (1988), 215–229,
  proof of Lemma 8.2, printed pp. 222–223. There, as a consequence of
  Bernstein–Deligne–Kazhdan, Lemma 5.4(iii), the identity
  `i_{G N(w)} ∘ w (σ) = i_{G M(w)} (σ)` is stated for all `σ ∈ R(M(w)*)` as an
  identity in `R(G*)`. Here `R(G*)` is the quotient of `R₀(G*) ⊗_ℤ ℂ` by the
  root-of-unity scaling relations `[π^c] − c[π]` (§2, printed pp. 216–217). The
  formulas (a) and (b) of Lemma 8.2, which the identity serves, are congruences
  modulo `R(G*)°`. Here the identity is proved as an equality of twisted
  distributions.
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley-Wiener theorem for
  reductive p-adic groups*, Journal d'Analyse Mathématique 47 (1986), 180–192,
  §5.4, Lemma (iii), printed pp. 189–190, the ordinary identity of normalized
  inductions from associated Levi subgroups.
- L. Clozel, *Characters of non-connected, reductive p-adic groups*, Canadian
  Journal of Mathematics 39 (1987), 149–167, Theorem 1, local integrability of
  twisted characters, used through `twistedCharacterLocalIntegrability`.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour
  GL(n) en caractéristique non nulle*, Mém. Soc. Math. France 124 (2011), II.4.5,
  the twisted induced character formula used on the σ-regular set.
