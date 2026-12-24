# Products of Arthur's normalized Weyl operators on quasi-split unitary groups at tempered parameters

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in Appendix A, §A.6 (pp. 151–156):
for an irreducible tempered representation \(\pi\) of \(M\) and Weyl elements
\(w\colon M\to M'\) and \(w'\colon M'\to M''\),
\[
R_P(w'w,\pi_\lambda)=R_{P'}(w',w\pi_\lambda)\circ R_P(w,\pi_\lambda),
\]
where \(R_P(w,\pi_\lambda)=R_P(w,\pi_\lambda,\phi_\lambda)\) is normalized by the
L-parameter \(\phi\) of \(\pi\) (§1.7, the paragraph before the proposition),
and the scalars of the proof are the epsilon factors
\(\epsilon(\tfrac12,\pi_\lambda,\rho^\vee)\) and the
\(\lambda\)-factors of §A.6. The same-Levi operators in the proof are those of
J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3: the
unnormalized operator \(J_{P'|P}(\pi_\lambda)\) of (2.3.7) for Arthur's
measures, normalized as
\(R_{P'|P}(\pi_\lambda,\psi_\lambda)=r_{P'|P}(\psi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)\)
(2.3.8), with the multiplicativity
\(R_{P''|P}=R_{P''|P'}\circ R_{P'|P}\) of Proposition 2.3.1.

Only p-adic base fields are covered here; the real and complex cases are
treated separately.

## Statement

`UnitaryTemperedProductStatement.{u, v, w, y, uP, uA, vL, wL, i, g, r, o, a, z} : Prop`
is `UnitaryArthurCorrectionProductStatement` (module
`Langlands.Endoscopy.GenericIntertwining.UnitaryArthurCorrectionProductStatement`)
with its central hypothesis replaced by a tempered Levi parameter of the
twisted representation, and with the parameter of the scalars quantified in
the conclusion. It quantifies over

- a p-adic field `F` with a quadratic extension `E₀` (a p-adic field with
  `[Algebra F.Carrier E₀.Carrier]`, `Algebra.IsQuadraticExtension` and
  `IsScalarTower (Padic p) F.Carrier E₀.Carrier`), an additive character `ψ` of
  `F` over the base extension `E = baseExtension F`, constants
  `C : PadicClassical.Constants F E ψ`, a `ψ_F`-self-dual Haar measure `μF` on
  `F` and conventions `N : Conventions F E`; the group is defined over `F`
  itself, with `E.field` mapping to `F.Carrier` by
  `PadicClassical.baseAlgebra F F.Carrier` (module
  `Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame`), and to `E₀.Carrier`
  through `F.Carrier`;
- a family `b : SplitBC.Family`, `n`, cut sequences `c₁ c₂ c₃ : Cuts n`, block
  characters `wt`, pairs `pair : Weight (SplitBC.size b n) → Pair F E` with
  continuity proofs `cont`, and a subgroup `K` of
  `QuasiSplitUnitary.points F E₀ b n`; weights, lattices and signed
  transformations are those of the `SplitBC.size b n` absolute coordinates;
- `Form (Unitary.level b c₁)` for the levels `ClassicalTits.Unitary.level b cᵢ`,
  signed transformations `w`, `w'` with `w` without sign changes
  (`w.valid .linear`) and `(Unitary.level b c₁).Relative (Unitary.level b c₂) w`,
  and paths `P`, `A`, `R` and cocharacters `x`, `c` with
  `ClassicalWeight.Realizes` and `ClassicalFold.Realizes` for the levels
  `Unitary.level b cᵢ`;
- a realization
  `h : (Unitary.frame F E₀ b n).Realizes (Unitary.level b c₁) (std c₁) E.field`
  of the level on the Levi subgroup of
  `std cᵢ = QuasiSplitUnitary.standardParabolic F E₀ b cᵢ`, for the frame
  `ClassicalTits.Unitary.frame F E₀ b n` over `E₀`;
- lifts `r : Lift (std c₁) (std c₂)`, `s : Lift (std c₂) (std c₃)`,
  `t : Lift (std c₁) (std c₃)` with a Tits correction
  `q : ClassicalTits.Correction h w w' r s t` (module
  `Langlands.Endoscopy.Classical.TitsProduct`): a split central cocharacter
  `q.x` equal to `defect k w w'`, a product relation `q.p : LiftProduct r s t`
  and the identities `q.p.z⁻¹ = Frame.eval h q.x (-1)` and `q.p.z ^ 2 = 1`;
- a representation `π` of `M₁ = (std c₁).M` on a nonzero complex vector space
  `V`, families `Jπ z : SameLeviFamily M₁ π_z` and
  `Jπ' z : SameLeviFamily M₂ (r.act π_z)` with `M₂ = (std c₂).M`, and a
  parameter `s₀`;
- an intermediate field `D : Extension F` of the specified algebraic closure
  of `F` with a `ℚ_p`-algebra isomorphism `κ : D ≃ E₀`, a correspondence
  `cGL : FullMap E₀` for the general linear groups over `E₀`, a quadratic
  character `qD` of the Weil group `W_F`, a local packet system `Λ` over
  `W_F`, a parameter `ψL` of the unitary group `U_{N_-}` of index
  `QuasiSplitUnitary.unitaryIndex qD N_-` with
  `N_- = SplitBC.size b (n - c₁.last)`, an identification `e` of the group of
  the packet of `ψL` with `QuasiSplitUnitary.points F E₀ b (n - c₁.last)`,
  weight spaces `X : Weight (SplitBC.size b n) → Σ d, LRep … d` (parameters in
  matrix form of the Weil group `W_D = weilSubgroup F D`), and an inducing
  model: representations `τ k` of `GL_{width k}(E₀)` for the blocks `k` and
  `σ` of `QuasiSplitUnitary.points F E₀ b (n - c₁.last)`.

Write `π_z = unramifiedTwist π (unitaryBlockValuation F E₀ b c₁) q_{E₀} z`, with
`q_{E₀}` the residue cardinality of `E₀`, so that `π_z = π ⊗ q_{E₀}^{-⟨z, H(·)⟩}`
with `H` the valuations of the block determinants; `S₁ = parabolicsWithLevi std M₁`
and `S₂ = parabolicsWithLevi std M₂`; and `μ = unitaryArthurMeasure F E₀ b n μF`,
Arthur's measures on the quotients (2.3.7). The normalized values are
```
Rπ  = SameLeviFamily.normalizedValue K S₁ π_· Jπ
        (normalizingFactor std M₁ N (frameWeightData (Unitary.frame F E₀ b n) (Unitary.level b c₁)
          wt pair cont)) s₀
Rπ' = SameLeviFamily.normalizedValue K S₂ (fun z => r.act π_z) Jπ'
        (normalizingFactor std M₂ N (frameWeightData (Unitary.frame F E₀ b n) (Unitary.level b c₂)
          (w.act ∘ wt) (pair ∘ (weightTransport w).symm) _)) s₀
```
that is, the values at `s₀` of \(r_z^{-1}J_z\) on `S₁` and of \(r'_z{}^{-1}J'_z\)
on `S₂`, with the normalizing factor of `M₂` taken for the data transported by
`w` (modules `Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`,
`Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor` and
`Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData`).

The statement asserts that if

1. the frame reads `r.rep` as the type `A` Tits matrix
   `ClassicalTits.matrix .linear E₀.Carrier w`;
2. `K` is compact and open, contains `r.rep`, and every `g` is `q * k` with
   `q ∈ Q.P`, `k ∈ K` for every `Q ∈ S₁`;
3. `π` is admissible and irreducible;
4. `cGL` satisfies `IsFullCorrespondence` (module
   `Langlands.Correspondence.FullSpecification`), and
   `QuasiSplitUnitary.IsTemperedLeviParameter F E₀ D κ b c₁ (GLNormalization.artinMap E₀ cGL) qD Λ ψL e X π_{s₀} τ σ`
   (module `Langlands.Endoscopy.GenericIntertwining.UnitaryLeviParameter`):
   `κ` is the identity on `F` and `qD` cuts out `D` (its kernel is `W_D`);
   `π_{s₀}` has the inducing model `(τ_k)_k, σ`; for the coordinates `i` of a
   block `k`, `X (e_i)` is a tempered L-parameter of `W_D` which is the
   L-parameter of `τ_k` under `cGL` through `W_{E₀} ≃ W_D`, and `X (-e_i)` is
   the dual of its conjugate by every element of `W_F` outside `W_D`; `X 0`
   has dimension `N_-` and is the restriction to `W_D` of the L-parameter of
   a tempered representative of `ψL`; and `σ` represents an occurrence in the packet of `ψL`; that is,
   `X` is a tempered L-parameter of `π_{s₀}`;
5. `Jπ` is meromorphic on `S₁` in the compact picture of `K` and realizes the
   same-Levi integrals for `μ` on `S₁`, and `Jπ'` satisfies the same two
   conditions on `S₂` for the family `r.act π_z`, on Borel measurable spaces
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
6. `Rπ.MultiplicativeOn S₁`, that is,
   `(Rπ Q' Q'').comp (Rπ Q Q') = Rπ Q Q''` for all `Q, Q', Q'' ∈ S₁`
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`);

then for every proof `hD` that `D` has degree `2` over `F`, every element
`σW` of `W_F` (in the model `ClassicalReflection.Tower.base F`) outside
`ClassicalReflection.Tower.sub F D`, and every parameter
`J : PadicClassical.Parameter ψ C.w (Unitary.level b c₁) P` whose pairs are
the unitary block pairs of `X`,
`UnitaryBlockPairs hD σW _ N_- (Unitary.level b c₁) X J.pair` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs`), and whose
splitting is a rank-one datum over the field `D`,
`J.splitting.IsQuadraticOver D` (module
`Langlands.Endoscopy.GenericIntertwining.PadicScalarData`), with
`B := J.factors R C.e C.ε C.system C.μ C.Φ`,
```
t.normalizedOperator π_{s₀} Rπ B.direct =
  ((std c₃).map (q.p.cast π_{s₀})).comp
    ((s.normalizedOperator (r.act π_{s₀}) Rπ' B.second).comp
      (r.normalizedOperator π_{s₀} Rπ B.first))
```
as intertwining maps from `(std c₁).ind π_{s₀}` to `(std c₃).ind (t.act π_{s₀})`.
Here `x.normalizedOperator π R κ` is
\(\kappa\,L(\tilde x)\circ R_{\tilde x^{-1}E\tilde x|D}(\pi)\) (module
`Langlands.Endoscopy.GenericIntertwining.LeftNormalized`), and
`(std c₃).map (q.p.cast π_{s₀})` identifies the induced spaces of
`s.act (r.act π_{s₀})` and `t.act π_{s₀}` without changing values.

## Notes

- The scalars of `B` are the epsilon factors at `1/2` of the unitary block
  pairs of `X` (for `β = χ - χ'`, the induction to `W_F` of the factor pair of
  `X χ ⊗ (X χ')^∨` if `χ' ≠ -χ`, and the factor pair of the signed Asai
  representation of `X χ` if `χ' = -χ`), the Weil–Deligne pairs of the
  L-parameter of `π_{s₀}` on the restricted coroots, and the `λ`-factors of
  the rank-one fields of the splitting over `D`. `J.factors` depends on `J`
  only through `J.pair` and `J.splitting` (module
  `Langlands.Endoscopy.GenericIntertwining.PadicClassical`); the
  conclusion quantifies over all such parameters `J`. The existence of such a
  `J` whose torus gives the central character of `π_{s₀}` at the elements
  `y(-1)` of the split centre is not stated in this module. These elements have
  finite order, so the twist does not change the central character there, and
  with such a `J` the central hypothesis of
  `UnitaryArthurCorrectionProductStatement` holds for `π`. This file states
  the result and does not prove it.
- The statement is a reduction of Proposition 1.7.2 to the multiplicativity of
  Arthur's normalized operators (hypothesis 6). Their compatibility with
  conjugation is the content of `UnitaryNormalizedConjugationStatement`
  (module
  `Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationStatement`).
- The block characters `wt` and the pairs `pair` of the normalizing factor are
  arbitrary. When `pair` is the family of pairs of the L-parameter of `π`
  (so that its twist at `s₀` by the block exponents gives the unitary block
  pairs of `X`) and `wt` matches the block valuation, `Rπ` is Arthur's
  normalized operator \(R_{Q'|Q}(\pi_{s_0},\phi_{s_0})\) of (2.3.8) on `S₁`, and
  both sides are the operators of Proposition 1.7.2 at \(\lambda = s_0\).
  `PadicArthurInversionsStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions`) writes the
  normalizing factor for the conventions `N = C.conventions` at the pair
  `((std c₁).toLevi, r.pullback)` as a Weyl multiplier times quotients of
  local factors.
- Hypothesis 4 asks for a tempered L-parameter of `π_{s₀}`. In
  Proposition 1.7.2 the representation `π` is tempered, and `π_λ` has the
  tempered parameter \(\phi_\lambda\) when \(\lambda\) is imaginary: the
  statement covers these values of the proposition, one value at a time, and
  not the values at which \(\phi_\lambda\) is not tempered.
- The degree hypothesis `hD` and the element `σW` enter only through
  `UnitaryBlockPairs`, which uses them to form the Asai representations.
- `SameLeviFamily.normalizedValue` is a choice of values on `S₁`; by
  `NormalizedValueUniqueStatement` the values on `S₁` do not depend on it.
