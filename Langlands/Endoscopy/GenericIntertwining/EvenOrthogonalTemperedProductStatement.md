# Products of Arthur's normalized Weyl operators on quasi-split `SO_{2m+2}` at tempered parameters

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

`EvenOrthogonalTemperedProductStatement.{u, v, w, y, uP, uA, vL, wL, i, g, r, o, a, z} : Prop`
is `EvenOrthogonalArthurCorrectionProductStatement` (module
`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurCorrectionProductStatement`)
on the matrix model `EvenOrthogonal.MatrixModel.points m d` of the quasi-split
group `SO_{2m+2}` of discriminant `d`, with its central hypothesis replaced by a
tempered Levi parameter of the twisted representation for a standard flag
without wing, and with the parameter of the scalars quantified in the
conclusion. It quantifies over

- a p-adic field `F`, an additive character `ψ` of `F` over the base extension
  `E = baseExtension F`, constants `C : PadicClassical.Constants F E ψ`, a
  `ψ_F`-self-dual Haar measure `μF` on `F` and conventions
  `N : Conventions F E`; the group is defined over `F` itself, with
  `E.field` mapping to `F.Carrier` by `PadicClassical.baseAlgebra F F.Carrier`
  (module `Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame`);
- `m`, `d ∈ Fˣ`, standard flags `f₁ f₂ f₃ : StandardFlag m d`, a field `L` of
  characteristic zero with an `F`-algebra structure and an element `ρ` with
  `ρ ^ 2 = d` in `L`; the frame is `Even.frame m d ρ hρ`, which reads the group in
  the split coordinates over `L`, and `E.field` maps to `L` through `F`;
- block characters `wt`, pairs `pair : Weight (m + 1) → Pair F E` with continuity
  proofs `cont`, and a subgroup `K` of `EvenOrthogonal.MatrixModel.points m d`;
- `Form (Even.level f₁ ρ)`, signed transformations `w`, `w'` with
  `(Even.level f₁ ρ).Relative (Even.level f₂ ρ) w`, and paths `P`, `A`, `R` and
  cocharacters `x`, `c` with `ClassicalWeight.Realizes` and
  `ClassicalFold.Realizes` for the levels `Even.level fᵢ ρ`;
- a realization
  `h : (Even.frame m d ρ hρ).Realizes (Even.level f₁ ρ) (std f₁) E.field` of the
  level on the Levi subgroup of `std fᵢ = EvenOrthogonal.MatrixModel.standardParabolic F fᵢ`;
- lifts `r : Lift (std f₁) (std f₂)`, `s : Lift (std f₂) (std f₃)`,
  `t : Lift (std f₁) (std f₃)` with a Tits correction
  `q : ClassicalTits.Correction h w w' r s t` (module
  `Langlands.Endoscopy.Classical.TitsProduct`): a split central cocharacter
  `q.x` equal to `defect k w w'`, a product relation `q.p : LiftProduct r s t`
  and the identities `q.p.z⁻¹ = Frame.eval h q.x (-1)` and `q.p.z ^ 2 = 1`;
- a representation `π` of `M₁ = (std f₁).M` on a complex vector space `V`,
  families `Jπ z : SameLeviFamily M₁ π_z` and
  `Jπ' z : SameLeviFamily M₂ (r.act π_z)` with `M₂ = (std f₂).M`, and a
  parameter `s₀`;
- a correspondence `cGL : FullMap F` for the general linear groups over `F`,
  a local packet system `Λ` over the Weil group `W_F`, a character datum
  `η : Option (Quadratic W_F)`, a parameter `ψL` of the even orthogonal index
  `evenIndex (m - f₁.cuts.last) η` of the residual group
  `G_- = EvenOrthogonal.MatrixModel.points (m - f₁.cuts.last) d`, an
  identification `e` of the identity subgroup of the group of the packet of
  `ψL` with `G_-(F)`, weight spaces `X : Weight (m + 1) → Σ n, LRep … n`
  (parameters in matrix form over the model `ClassicalReflection.Tower.base F`
  of `W_F`), and a block inducing model: representations `τ k` of
  `GL_{width k}(F)` for the blocks `k` and `σ` of `G_-(F)`.

Write `π_z = unramifiedTwist π (evenOrthogonalBlockValuation F f₁) q_F z`, with
`q_F` the residue cardinality of `F`, so that `π_z = π ⊗ q_F^{-⟨z, H(·)⟩}` with `H`
the block valuation of `M₁`; `S₁ = parabolicsWithLevi std M₁` and
`S₂ = parabolicsWithLevi std M₂`; and `μ = evenOrthogonalArthurMeasure F m d μF`,
Arthur's measures on the quotients (2.3.7) (module
`Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure`). The
normalized values are
```
Rπ  = SameLeviFamily.normalizedValue K S₁ π_· Jπ
        (normalizingFactor std M₁ N (frameWeightData (Even.frame m d ρ hρ) (Even.level f₁ ρ)
          wt pair cont)) s₀
Rπ' = SameLeviFamily.normalizedValue K S₂ (fun z => r.act π_z) Jπ'
        (normalizingFactor std M₂ N (frameWeightData (Even.frame m d ρ hρ) (Even.level f₂ ρ)
          (w.act ∘ wt) (pair ∘ (weightTransport w).symm) _)) s₀
```
that is, the values at `s₀` of \(r_z^{-1}J_z\) on `S₁` and of \(r'_z{}^{-1}J'_z\)
on `S₂`, with the normalizing factor of `M₂` taken for the data transported by
`w` (modules `Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`,
`Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor` and
`Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData`).

The statement asserts that if

1. the frame reads `r.rep` as the Tits matrix
   `ClassicalTits.matrix .even L w`;
2. `K` is compact and open, contains `r.rep`, and every `g` is `q * k` with
   `q ∈ Q.P`, `k ∈ K` for every `Q ∈ S₁`;
3. `π` is admissible and irreducible;
4. `cGL` satisfies `IsFullCorrespondence` (module
   `Langlands.Correspondence.FullSpecification`), and
   `EvenOrthogonal.MatrixModel.IsTemperedBlockLeviParameter F f₁ ρ (GLNormalization.artinMap F cGL) Λ η ψL e X π_{s₀} τ σ`
   (module `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter`):
   `f₁` has no wing, and if `f₁.cuts.last = m` then `d` is not a square;
   `π_{s₀}` has the block inducing model `(τ_k)_k, σ`; `η` is the discriminant
   character of `d`; the weight spaces `X (±e_i)` for the coordinates `i` of a
   block `k` are a tempered L-parameter of `τ_k` and its dual; `X 0` is the
   L-parameter of a tempered representative of `ψL`; and `σ` maps nonzero and
   equivariantly into the restriction to `G_-(F)` of a member of the packet of
   `ψL`; that is, `X` is a tempered L-parameter of `π_{s₀}`;
5. `Jπ` is meromorphic on `S₁` in the compact picture of `K` and realizes the
   same-Levi integrals for `μ` on `S₁`, and `Jπ'` satisfies the same two
   conditions on `S₂` for the family `r.act π_z`, on Borel measurable spaces
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
6. `Rπ.MultiplicativeOn S₁`, that is,
   `(Rπ Q' Q'').comp (Rπ Q Q') = Rπ Q Q''` for all `Q, Q', Q'' ∈ S₁`
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`);

then for every square root `ζ` of `d` in `AlgebraicClosure F` and every
parameter `J : PadicClassical.Parameter ψ C.w (Even.level f₁ ρ) P` whose pairs
are the block pairs of `X`, `BlockPairs (Even.level f₁ ρ) X J.pair` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs`), and whose
splitting is the one of the discriminant, `J.splitting.ForDiscriminant d ζ`
(module `Langlands.Endoscopy.GenericIntertwining.EvenDiscriminant`: the split
datum when `d` is a square, and otherwise a quadratic splitting over `F(ζ)`),
with `B := J.factors R C.e C.ε C.system C.μ C.Φ`,
```
t.normalizedOperator π_{s₀} Rπ B.direct =
  ((std f₃).map (q.p.cast π_{s₀})).comp
    ((s.normalizedOperator (r.act π_{s₀}) Rπ' B.second).comp
      (r.normalizedOperator π_{s₀} Rπ B.first))
```
as intertwining maps from `(std f₁).ind π_{s₀}` to `(std f₃).ind (t.act π_{s₀})`.
Here `x.normalizedOperator π R κ` is
\(\kappa\,L(\tilde x)\circ R_{\tilde x^{-1}E\tilde x|D}(\pi)\) (module
`Langlands.Endoscopy.GenericIntertwining.LeftNormalized`), and
`(std f₃).map (q.p.cast π_{s₀})` identifies the induced spaces of
`s.act (r.act π_{s₀})` and `t.act π_{s₀}` without changing values.

## Notes

- The scalars of `B` are the epsilon factors at `1/2` of the block pairs of
  `X`, the Weil–Deligne pairs of the L-parameter of `π_{s₀}` on the restricted
  coroots, and the `λ`-factors of the rank-one fields of the splitting;
  `J.factors` depends on `J` only through `J.pair` and `J.splitting`
  (module `Langlands.Endoscopy.GenericIntertwining.PadicClassical`). So all
  parameters `J` in the conclusion with the same splitting give the same
  scalars; by the first part of `EvenLeviScalarStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.EvenLeviScalar`) such a `J` exists
  for any continuous block pairs of `X` and any splitting of the discriminant,
  and it can be chosen so that its torus gives the central character of
  `π_{s₀}` at the elements `y(-1)`.
  These elements have finite order, so the twist does not change the central
  character there, and the central hypothesis of
  `EvenOrthogonalArthurCorrectionProductStatement` holds for `π`. This file states
  the result and does not prove it.
- The statement is a reduction of Proposition 1.7.2 to the multiplicativity of
  Arthur's normalized operators (hypothesis 6). Their compatibility with
  conjugation is the content of `EvenOrthogonalNormalizedConjugationStatement`
  (module
  `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement`).
- The block characters `wt` and the pairs `pair` of the normalizing factor are
  arbitrary. When `pair` is the family of pairs of the L-parameter of `π`
  (so that its twist at `s₀` by the block exponents gives the block pairs of
  `X`) and `wt` matches the block valuation, `Rπ` is Arthur's normalized
  operator \(R_{Q'|Q}(\pi_{s_0},\phi_{s_0})\) of (2.3.8) on `S₁`, and both sides
  are the operators of Proposition 1.7.2 at \(\lambda = s_0\).
  `PadicArthurInversionsStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions`) writes the
  normalizing factor for the conventions `N = C.conventions` at the pair
  `((std f₁).toLevi, r.pullback)` as a Weyl multiplier times quotients of
  local factors.
- Hypothesis 4 asks for a tempered L-parameter of `π_{s₀}`. In
  Proposition 1.7.2 the representation `π` is tempered, and `π_λ` has the
  tempered parameter \(\phi_\lambda\) when \(\lambda\) is imaginary: the
  statement covers these values of the proposition, one value at a time, and
  not the values at which \(\phi_\lambda\) is not tempered.
- `SameLeviFamily.normalizedValue` is a choice of values on `S₁`; by
  `NormalizedValueUniqueStatement` the values on `S₁` do not depend on it.
- Flags with a wing have their own Levi parameter predicate,
  `EvenOrthogonal.MatrixModel.IsTemperedWingLeviParameter`, and are not covered
  here. For a flag without wing with `f₁.cuts.last = m` and `d` a square, the
  residual group `SO_2` is a split torus; `IsTemperedBlockLeviParameter`
  excludes this case, which this statement therefore does not cover either.
