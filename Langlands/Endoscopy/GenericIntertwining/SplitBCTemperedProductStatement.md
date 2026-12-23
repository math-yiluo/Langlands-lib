# Products of Arthur's normalized Weyl operators on `Sp_{2n}` and `SO_{2n+1}` at tempered parameters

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

`SplitBCTemperedProductStatement.{u, v, y, uP, uA, vL, wL, i, g, r, o, a, z} : Prop`
is `SplitBCArthurCorrectionProductStatement` (module
`Langlands.Endoscopy.GenericIntertwining.SplitBCArthurCorrectionProductStatement`)
with its central hypothesis replaced by a tempered Levi parameter of the
twisted representation, and with the parameter of the scalars quantified in
the conclusion. It quantifies over

- a p-adic field `F`, an additive character `ψ` of `F` over the base extension
  `E = baseExtension F`, constants `C : PadicClassical.Constants F E ψ`, a
  `ψ_F`-self-dual Haar measure `μF` on `F` and conventions
  `N : Conventions F E`; the group is defined over `F` itself, with
  `E.field` mapping to `F.Carrier` by `PadicClassical.baseAlgebra F F.Carrier`
  (module `Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame`);
- a family `b : SplitBC.Family`, `n`, cut sequences `c₁ c₂ c₃ : Cuts n`, block
  characters `wt`, pairs `pair : Weight n → Pair F E` with continuity proofs
  `cont`, and a subgroup `K` of `SplitBC.points b n F.Carrier`;
- `Form (BC.level b c₁)`, signed transformations `w`, `w'` with
  `(BC.level b c₁).Relative (BC.level b c₂) w`, and paths `P`, `A`, `R` and
  cocharacters `x`, `c` with `ClassicalWeight.Realizes` and
  `ClassicalFold.Realizes` for the levels `BC.level b cᵢ`;
- a realization `h : (BC.frame F b n).Realizes (BC.level b c₁) (std c₁) E.field`
  of the level on the Levi subgroup of `std cᵢ = SplitBC.standardParabolic F cᵢ`;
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
- a correspondence `cGL : FullMap F` for the general linear groups over `F`,
  a local packet system `Λ` over the Weil group `W_F`, a parameter `ψL` of the
  classical factor `G_- = SplitBC.points b (n - c₁.last)` of `M₁`, an
  identification `e` of the group of the packet of `ψL` with `G_-(F)`, weight
  spaces `X : Weight n → Σ d, LRep … d` (parameters in matrix form over the
  model `ClassicalReflection.Tower.base F` of `W_F`), and an inducing model:
  representations `τ k` of `GL_{width k}(F)` for the blocks `k` and `σ` of
  `G_-(F)`.

Write `π_z = unramifiedTwist π (splitBCBlockValuation F b c₁) q_F z`, with `q_F`
the residue cardinality of `F`, so that `π_z = π ⊗ q_F^{-⟨z, H(·)⟩}` with `H` the
valuations of the block determinants; `S₁ = parabolicsWithLevi std M₁` and
`S₂ = parabolicsWithLevi std M₂`; and `μ = splitBCArthurMeasure F b n μF`,
Arthur's measures on the quotients (2.3.7). The normalized values are
```
Rπ  = SameLeviFamily.normalizedValue K S₁ π_· Jπ
        (normalizingFactor std M₁ N (frameWeightData (BC.frame F b n) (BC.level b c₁)
          wt pair cont)) s₀
Rπ' = SameLeviFamily.normalizedValue K S₂ (fun z => r.act π_z) Jπ'
        (normalizingFactor std M₂ N (frameWeightData (BC.frame F b n) (BC.level b c₂)
          (w.act ∘ wt) (pair ∘ (weightTransport w).symm) _)) s₀
```
that is, the values at `s₀` of \(r_z^{-1}J_z\) on `S₁` and of \(r'_z{}^{-1}J'_z\)
on `S₂`, with the normalizing factor of `M₂` taken for the data transported by
`w` (modules `Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`,
`Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor` and
`Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData`).

The statement asserts that if

1. the frame reads `r.rep` as the Tits matrix
   `ClassicalTits.matrix (BC.kind b) F.Carrier w`;
2. `K` is compact and open, contains `r.rep`, and every `g` is `q * k` with
   `q ∈ Q.P`, `k ∈ K` for every `Q ∈ S₁`;
3. `π` is admissible and irreducible;
4. `cGL` satisfies `IsFullCorrespondence` (module
   `Langlands.Correspondence.FullSpecification`), and
   `SplitBC.IsTemperedLeviParameter F b c₁ (GLNormalization.artinMap F cGL) Λ ψL e X π_{s₀} τ σ`
   (module `Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter`):
   `π_{s₀}` has the inducing model `(τ_k)_k, σ`, the weight spaces `X (±e_i)`
   for the coordinates `i` of a block `k` are a tempered L-parameter of `τ_k`
   and its dual, `X 0` is the L-parameter of a tempered representative of
   `ψL`, and `σ` represents an occurrence in the packet of `ψL`; that is,
   `X` is a tempered L-parameter of `π_{s₀}`;
5. `Jπ` is meromorphic on `S₁` in the compact picture of `K` and realizes the
   same-Levi integrals for `μ` on `S₁`, and `Jπ'` satisfies the same two
   conditions on `S₂` for the family `r.act π_z`, on Borel measurable spaces
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
6. `Rπ.MultiplicativeOn S₁`, that is,
   `(Rπ Q' Q'').comp (Rπ Q Q') = Rπ Q Q''` for all `Q, Q', Q'' ∈ S₁`
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`);

then for every parameter `J : PadicClassical.Parameter ψ C.w (BC.level b c₁) P`
whose pairs are the block pairs of `X`,
`BlockPairs (BC.level b c₁) X J.pair` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs`), and whose
splitting is `.split`, with `B := J.factors R C.e C.ε C.system C.μ C.Φ`,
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

- The scalars of `B` are the epsilon factors at `1/2` of the block pairs of
  `X`, the Weil–Deligne pairs of the L-parameter of `π_{s₀}` on the restricted
  coroots, and the `λ`-factors of the split rank-one fields; `J.factors`
  depends on `J` only through `J.pair` and `J.splitting`
  (module `Langlands.Endoscopy.GenericIntertwining.PadicClassical`). So all
  parameters `J` in the conclusion give the same scalars; by
  `SplitBCBlockParameterStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.SplitBCBlockParameter`) such a `J`
  exists for any continuous block pairs of `X`, and it can be chosen so that
  its torus gives the central character of `π_{s₀}` at the elements `y(-1)`.
  These elements have finite order, so the twist does not change the central
  character there, and the central hypothesis of
  `SplitBCArthurCorrectionProductStatement` holds for `π`. This file states
  the result and does not prove it.
- The statement is a reduction of Proposition 1.7.2 to the multiplicativity of
  Arthur's normalized operators (hypothesis 6). Their compatibility with
  conjugation is the content of `SplitBCNormalizedConjugationStatement`
  (module
  `Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement`).
- The block characters `wt` and the pairs `pair` of the normalizing factor are
  arbitrary. When `pair` is the family of pairs of the L-parameter of `π`
  (so that its twist at `s₀` by the block exponents gives the block pairs of
  `X`) and `wt` matches the block valuation, `Rπ` is Arthur's normalized
  operator \(R_{Q'|Q}(\pi_{s_0},\phi_{s_0})\) of (2.3.8) on `S₁`, and both sides
  are the operators of Proposition 1.7.2 at \(\lambda = s_0\).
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
- `SameLeviFamily.normalizedValue` is a choice of values on `S₁`; by
  `NormalizedValueUniqueStatement` the values on `S₁` do not depend on it.
