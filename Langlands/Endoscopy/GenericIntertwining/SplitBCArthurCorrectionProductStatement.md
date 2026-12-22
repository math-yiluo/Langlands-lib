# Products of Arthur's normalized Weyl operators on `Sp_{2n}` and `SO_{2n+1}` for Tits corrections

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in Appendix A, §A.6 (pp. 151–156):
for Weyl elements \(w_1\colon M_1\to M_2\) and \(w_2\colon M_2\to M_3\),
\[
R_{P_1}(w_2w_1,\pi_\lambda)=R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda).
\]
The same-Levi operators in the proof are those of J. Arthur, *The endoscopic
classification of representations: orthogonal and symplectic groups*, AMS
Colloquium Publications 61 (2013), §2.3: the unnormalized operator
\(J_{P'|P}(\pi_\lambda)\) of (2.3.7) for Arthur's measures, normalized as
\(R_{P'|P}(\pi_\lambda,\psi_\lambda)=r_{P'|P}(\psi_\lambda)^{-1}J_{P'|P}(\pi_\lambda)\)
(2.3.8). The proof of the proposition uses two properties of these operators:
the multiplicativity \(R_{P''|P}=R_{P''|P'}\circ R_{P'|P}\) (Arthur,
Proposition 2.3.1) and their compatibility with conjugation by representatives
of Weyl elements.

Only p-adic base fields are covered here; the real and complex cases are
treated separately.

## Statement

`SplitBCArthurCorrectionProductStatement.{u, v, y} : Prop` specializes
`ClassicalProductStatement` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement`) to the
constants `C`, to the split groups `Sp_{2n}` and `SO_{2n+1}` and to Arthur's normalized
same-Levi operators. It quantifies over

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
  `(BC.level b c₁).Relative (BC.level b c₂) w`, and paths `P`, `A`, `R` with
  `ClassicalWeight.Realizes` and `ClassicalFold.Realizes` for the levels
  `BC.level b cᵢ`;
- a parameter `J : PadicClassical.Parameter ψ C.w (BC.level b c₁) P`;
- a realization `h : (BC.frame F b n).Realizes (BC.level b c₁) (std c₁) E.field`
  of the level on the Levi subgroup of `std cᵢ = SplitBC.standardParabolic F cᵢ`;
- lifts `r : Lift (std c₁) (std c₂)`, `s : Lift (std c₂) (std c₃)`,
  `t : Lift (std c₁) (std c₃)` with a Tits correction
  `q : ClassicalTits.Correction h w w' r s t` (module
  `Langlands.Endoscopy.Classical.TitsProduct`): a split central cocharacter `x`
  equal to `defect k w w'`, a product relation `q.p : LiftProduct r s t` and the
  identities `q.p.z⁻¹ = Frame.eval h x (-1)` and `q.p.z ^ 2 = 1`;
- a representation `π` of `M₁ = (std c₁).M` on a complex vector space `V`, families
  `Jπ z : SameLeviFamily M₁ π_z` and `Jπ' z : SameLeviFamily M₂ (r.act π_z)`
  with `M₂ = (std c₂).M`, and a parameter `s₀`.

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
4. `π (Frame.eval h y (-1)) v = J.torus y • v` for every split central
   cocharacter `y` of `BC.level b c₁` and every `v`, that is, `J` gives the
   values of the central character of `π` at the elements `y(-1)`;
5. `Jπ` is meromorphic on `S₁` in the compact picture of `K` and realizes the
   same-Levi integrals for `μ` on `S₁`, and `Jπ'` satisfies the same two
   conditions on `S₂` for the family `r.act π_z`, on Borel measurable spaces
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
6. `Rπ.MultiplicativeOn S₁`, that is,
   `(Rπ Q' Q'').comp (Rπ Q Q') = Rπ Q Q''` for all `Q, Q', Q'' ∈ S₁`
   (module `Langlands.Endoscopy.GenericIntertwining.SameLeviGallery`);

then, with `B := J.factors R C.e C.ε C.system C.μ C.Φ`,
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

- The statement is a reduction of Proposition 1.7.2 to the multiplicativity of
  Arthur's normalized operators (hypothesis 6). It does not assume their
  compatibility with conjugation: that is the content of
  `SplitBCNormalizedConjugationStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement`),
  whose hypotheses on `r` follow from hypotheses 1, 2 and 3 and from
  `(BC.level b c₁).Relative (BC.level b c₂) w`. The two same-Levi hypotheses
  of `ClassicalProductStatement` are then the instance of hypothesis 6 at
  `(std c₁).toLevi`, `r.pullback`, `t.pullback` and the instance of the
  conjugation relation at `r.pullback`, `t.pullback`. This file
  states the reduction and does not prove it.
- The block characters `wt` and the pairs `pair` are arbitrary. When `pair` is
  the family of pairs of the L-parameter of `π`, `wt` matches the block
  valuation and `s₀` is purely imaginary, `Rπ` is Arthur's normalized operator
  \(R_{Q'|Q}(\pi_{s_0})\) of (2.3.8) on `S₁`. `PadicArthurInversionsStatement`
  (module `Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions`)
  writes the normalizing factor for the conventions `N = C.conventions` at the
  pair `((std c₁).toLevi, r.pullback)` as a Weyl multiplier times quotients of
  local factors.
- The central hypothesis 4 is stated for `π`. The unramified twist does not
  change the values at `y(-1)`: these elements have finite order, so the
  valuations of their block determinants vanish.
- Compared with the first conjunct of `ClassicalModelProductStatement`, the
  Tits correction `q` and the realization `h` replace the Tits representatives
  of the three lifts (only that of `r` is kept, as hypothesis 1), and the
  central hypothesis 4 replaces the matrix model of the parameter and the
  GL-block occurrences.
- The parameter `J` enters only through the scalars of `B` and hypothesis 4;
  in `B` it describes
  `π_{s₀}`, while `pair` in the normalizing factor describes `π` before the
  twist, the twist being applied by the block exponents. At `s₀ = 0` both
  describe the same representation and `pair` may be taken to be `J.pair`.
- The statement concerns one representation `π_{s₀}`, that is, one value of
  the parameter \(\lambda\).
- `SameLeviFamily.normalizedValue` is a choice of values on `S₁`; by
  `NormalizedValueUniqueStatement` the values on `S₁` do not depend on it.
