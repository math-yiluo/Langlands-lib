# Meromorphic continuation of intertwining operators in the topology of pointwise convergence

Module `Langlands.Global.AdelicIntertwiningWeakContinuationProof`. Its single declaration,
`Langlands.Global.intertwiningWeakMeromorphicContinuation`, proves the Library statement
`Langlands.Global.IntertwiningWeakMeromorphicContinuationStatement.{u}` (module
`Langlands.Global.AdelicIntertwiningContinuationReduction`) at an arbitrary universe level `u`,
without hypotheses.

## Statement proved

The statement, as defined in `Langlands.Global.AdelicIntertwiningContinuationReduction`:

```lean
def IntertwiningWeakMeromorphicContinuationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q) (l' : M' ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
    IsRationalLeviSubgroup l' → IsIso (subgroupMultiplication l' iV) → l' ≫ π' = 𝟙 M' →
    IsWeylConjugation p l q l' w c →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hK' : IsIwasawaCompact q K) {N d : ℕ}
      (rho : MatrixRepresentation G (Fin N))
      (hsmooth : SmoothOfRelativeDimension d G.X.hom)
      (hcalc : AdelicDifferentialCommutator F G hsmooth) (φ : AdelicGroupPoints F G → ℂ),
      IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
      IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      ∃ (E : ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ)
        (D : Set (ComplexCharacterParameter F P)),
        IsMeromorphicInCoordinatesOn E D ∧
        ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
          E lam = hK.intertwiningOperator hK' iU l iV c π' w φ lam
```

Its binders and hypotheses are those of `IntertwiningMeromorphicContinuationStatement`. Its
conclusion is that there are

- a function `E` from `ComplexCharacterParameter F P` (that is, `X^*(P) ⊗ ℂ`) to the functions
  `G(𝔸) → ℂ`,
- a set `D` of parameters, and
- a real number `R₀`

such that `IsMeromorphicInCoordinatesOn E D` holds, where `G(𝔸) → ℂ` carries the product
topology (the topology of pointwise convergence), and such that
`E λ = hK.intertwiningOperator hK' iU l iV c π' w φ λ` for every `λ` with
`r.IsRegularParameter hA hT R₀ λ`. Here `IsMeromorphicInCoordinatesOn E D` (module
`Langlands.Analysis.Meromorphic.LinearCoordinates`) means that the parameter space is
finite-dimensional and that, for every complex linear isomorphism `e : ℂⁿ ≃ X^*(P) ⊗ ℂ`, the
function `E ∘ e` satisfies `IsMeromorphicOn` on `ℂⁿ` with domain of holomorphy `e ⁻¹' D`. The
function `hK.intertwiningOperator hK' iU l iV c π' w φ λ` is the Library form of `M(w, λ)φ`.
The page of the module `Langlands.Global.AdelicIntertwiningContinuationReduction` explains the
statement and its relation to the source.

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math.
Soc. 37 (2024), 187–234. The journal PDF is registered as
`bernstein-lapid-2024-meromorphic-continuation-eisenstein-published` with SHA-256
`6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`. Page numbers below are
journal pages. The journal prints the four results cited below under the headings "Theorem" and
"Proposition" without numbers, and refers to them elsewhere as Theorem 2.3, Theorem 3.3,
Theorem 7.2 and Proposition 8.4, after the subsections §2.3, §3.3, §7.2 and §8.4 in which they
stand. They are cited here in the same way.

- §8.5, *Meromorphic continuation of intertwining operators*, pp. 224–225. It begins "Next, we
  deduce the meromorphic continuation of the intertwining operators from that of the Eisenstein
  series". Its argument concludes on p. 225 with the formula
  `M(w, λ)φ = D̃(λ)⁻¹ (D(λ)((C_{G,Q} E(φ, λ))_{-wλ}))` and the words "and this provides
  meromorphic continuation of `M(w, λ)φ`". A Remark follows in the same subsection; it is not
  used here.
- Theorem 2.3, p. 191. Part (1): "In the number field case, the Eisenstein series `E(φ, λ)`,
  originally defined and holomorphic for `Re ⟨λ, α^∨⟩ ≫ 0 ∀ α ∈ Δ_P`, extends to a meromorphic
  function `λ ↦ E(φ, λ) ∈ 𝔉_umg(𝒳)` on `𝔛_P`." Part (3): "For any `w ∈ W(P, Q)`, the map
  `λ ↦ M(w, λ)φ`, taking values in a finite-dimensional linear subspace of `𝒜_Q`, admits a
  meromorphic continuation to `𝔛_P`". The statement proved here contains the continuation of
  part (3) for the topology of pointwise convergence and not its assertion of finite
  dimensionality.
- Theorem 3.3, p. 194, the principle of meromorphic continuation.
- Theorem 7.2, p. 212: "The system `Ξ_main(s)` is locally of finite type."
- Proposition 8.4, p. 223, with its proof on p. 224. The proof ends: "Finally, using (8.3) and
  the argument in the proof of Lemma 8.1, the system `Ξ_fnl(λ)` implies a system of the form
  considered in §7.2. Hence, it is locally of finite type by Theorem 7.2." The source continues,
  p. 224: "We can therefore invoke the principle of meromorphic continuation (Theorem 3.3) to the
  system `Ξ_fnl(λ)` to conclude the meromorphic continuation of `E(φ, λ)`, i.e., the first part
  of Theorem 2.3."

## Proof

The proof is a term that applies Library theorems to each other. It contains no other argument.
All names below are in the namespace `Langlands.Global` unless another namespace is written.
The descriptions of the intermediate statements are those of the docstrings of their
definitions.

1. `uniformGrowthLocalFiniteness` (module `Langlands.Global.AdelicLocalFinitenessProof`) proves
   `UniformGrowthLocalFinitenessStatement.{u}`: local finiteness of the system `Ξ_main`,
   Theorem 7.2 in the number field case, in the Fréchet form of its proof in §7.6.
2. `eisensteinSystemDomination` (module `Langlands.Global.AdelicEisensteinSystemDominationProof`)
   proves `EisensteinSystemDominationStatement.{u}`: Proposition 8.4 with Lemma 8.1 in the
   number field case, in Fréchet form, with the domination of `Ξ_fnl(λ)` by a system `Ξ_main` of
   §7.2 made explicit.
3. `eisensteinAnalyticSystem_of_localFiniteness_of_domination` (module
   `Langlands.Global.AdelicEisensteinAnalyticSystemReduction`), applied to the theorems of steps
   1 and 2, gives `EisensteinAnalyticSystemStatement.{u}`: the Eisenstein series of `φ` is
   characterized by an analytic system of linear equations whose solution sets are locally of
   finite type.
4. `Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic` (module
   `Langlands.Analysis.Meromorphic.ContinuationPrincipleHolomorphicProof`) proves
   `Langlands.Analysis.Meromorphic.MeromorphicContinuationHolomorphicStatement` at all universe
   levels. That statement consists of parts (2) and (3) and the openness assertion of part (1)
   of Theorem 3.3. It is used here at the universe levels `.{0, 0, u, u, 0}`.
5. `eisensteinMeromorphicContinuation_of_analyticSystem` (module
   `Langlands.Global.AdelicEisensteinContinuationReduction`), applied to the theorem of step 4
   and the result of step 3, gives `EisensteinMeromorphicContinuationStatement.{u}`:
   Theorem 2.3 (1) in the number field case, with the Fréchet formulation of the Corollary of
   §8.6 (p. 226). This statement assumes that the matrix size `N` of `rho` is positive.
6. `intertwiningConstantTermDifference` (module
   `Langlands.Global.AdelicIntertwiningDifferenceProof`) proves
   `IntertwiningConstantTermDifferenceStatement.{u}`, the difference-operator input of §8.5.
7. `intertwiningWeakMeromorphicContinuation_of_difference` (module
   `Langlands.Global.AdelicIntertwiningWeakContinuationReduction`) proves
   `IntertwiningWeakContinuationReductionStatement.{u}`, which is by definition the implication

   ```lean
   EisensteinMeromorphicContinuationStatement.{u} →
     IntertwiningConstantTermDifferenceStatement.{u} →
       IntertwiningWeakMeromorphicContinuationStatement.{u}
   ```

   Applied to the result of step 5 and the theorem of step 6, it gives the statement proved. The
   statement proved has no positivity hypothesis on `N`; the proof of
   `intertwiningWeakMeromorphicContinuation_of_difference` treats `N = 0` separately and uses
   its two premises only for `N > 0`.

The page of each module named above describes the proof of its theorem. In particular, the page
of `Langlands.Global.AdelicIntertwiningWeakContinuationReduction` describes how the proof of
step 7 follows the argument of §8.5 and where it differs from the source.
