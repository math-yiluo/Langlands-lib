# Conjugation of Arthur's normalized operators for `Sp_{2n}` and `SO_{2n+1}`

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 82–83. The unnormalized operator \(J_{P'|P}(\pi_\lambda)\) is the
meromorphic continuation of the integral over
\(N_{P'}(F) \cap N_P(F) \backslash N_{P'}(F)\) (2.3.7). Its measure is the
absolute value of the invariant form given by the Chevalley basis of the standard
splitting, together with the Haar measure on \(F\) that is self-dual for
\(\psi_F\). The normalized operator is
\(R_{P'|P}(\pi_\lambda, \psi_\lambda) = r_{P'|P}(\psi_\lambda)^{-1}
J_{P'|P}(\pi_\lambda)\) (2.3.8).

See Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§A.6, pp. 151–152, proof of Proposition 1.7.2. In the second equality on
p. 152 the authors move the normalized same-Levi operator \(R\) past
\(\ell(w_1, \pi_\lambda)\), a scalar multiple of left translation. In the next
equality they use Lemma A.6.1 to combine the two \(\ell\) factors. Moving
\(R\) past \(\ell\) requires the compatibility
\(L(\tilde x) \circ R_{Q'|Q}(\pi) =
R_{\tilde x Q'\tilde x^{-1}|\tilde x Q\tilde x^{-1}}(x\pi) \circ L(\tilde x)\)
for representatives \(\tilde x\) of Weyl elements. This file states it for the
split groups `Sp_{2n}` and `SO_{2n+1}`, for Arthur's measures and normalizing
factors, and for Tits representatives of signed permutations.

## Statement

`SplitBCNormalizedConjugationStatement.{u, v, y} : Prop` quantifies over a
p-adic field `F`, a family `b : SplitBC.Family` (`Sp_{2n}` or `SO_{2n+1}`), `n`,
cuts `c, c' : EvenOrthogonal.Cuts n`, an additive character `ψ`, a
`ψ`-self-dual Haar measure `μF` on `F`, conventions `C : Conventions F E`, block
characters `wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length →
ClassicalTits.Lattice n`, pairs `pair : Weight n → Pair F E` with continuity
proofs `cont`, a signed permutation `a : Signed n`, a Weyl lift
`x : Lift (std c) (std c')` of the matrix model `SplitBC.points b n F.Carrier`
(`std d = SplitBC.standardParabolic F d`), a subgroup `K`, a representation `π`
of `M = (std c).M` on a complex vector space `V`, families `J s` and `J' s`, and
a parameter `s₀`. Write

- `S = parabolicsWithLevi std M` and `S' = parabolicsWithLevi std M'`, with
  `M' = (std c').M` (module `Langlands.Endoscopy.GenericIntertwining.LeviChambers`);
- `π_s = unramifiedTwist π (splitBCBlockValuation F b c) q_F s`, where `q_F` is the
  residue cardinality of `F`, so that `π_s = π ⊗ q_F^{-⟨s, H(·)⟩}` with `H` the
  valuations of the block determinants (modules
  `Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist` and
  `Langlands.Endoscopy.GenericIntertwining.BlockValuation`);
- `μ = splitBCArthurMeasure F b n μF`, Arthur's measures on the quotients (2.3.7)
  (module `Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure`);
- `r s Q Q' = normalizingFactor std M C (frameWeightData (BC.frame F b n)
  (BC.level b c) wt pair cont) s Q Q'`, the normalizing factor of `M`;
- `r' s Q₁ Q₁' = normalizingFactor std M' C (frameWeightData (BC.frame F b n)
  (BC.level b c') (fun i => a.act (wt i)) (fun β => pair ((weightTransport a).symm β))
  _) s Q₁ Q₁'`, the normalizing factor of `M'` for the transported data: block
  characters `a ∘ wt` and pairs `pair ∘ (weightTransport a)⁻¹` (modules
  `Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor` and
  `Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData`).

The families are `J s : SameLeviFamily M π_s` and
`J' s : SameLeviFamily M' (x.act π_s)`. The statement asserts that if

1. the frame `BC.frame F b n` reads the representative `x.rep` as the Tits matrix
   `ClassicalTits.matrix (BC.kind b) F.Carrier a` (module
   `Langlands.Endoscopy.Classical.TitsSplitBC`);
2. `a.act z ∈ (BC.level b c').splitCenter ↔ z ∈ (BC.level b c).splitCenter` for
   every `z`, that is, `a` carries the split central cocharacters of `M` onto those
   of `M'`;
3. `K` is compact and open and contains `x.rep`;
4. every `g` is `q * k` with `q ∈ Q.P` and `k ∈ K`, for every `Q` in `S`;
5. `π` is admissible and irreducible;
6. `J` is meromorphic on `S` in the compact picture of `K`
   (`SameLeviFamily.MeromorphicOn K S π_· J`) and realizes the same-Levi integrals
   for `μ` on `S` (`SameLeviFamily.RealizesOn S π_· μ J`), on Borel measurable
   spaces (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
7. `J'` satisfies the same two conditions on `S'` for the family `x.act π_s`;

then
`SameLeviFamily.Conjugates x (SameLeviFamily.normalizedValue K S π_· J r s₀)
(SameLeviFamily.normalizedValue K S' (fun s => x.act π_s) J' r' s₀)` (modules
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily` and
`Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`). That is,
for all `Q, Q'` with transports `Q₁ = x̃ Q x̃⁻¹`, `Q₁' = x̃ Q' x̃⁻¹`,
`L(x̃) ∘ R_{Q'|Q}(π_{s₀}) = R'_{Q₁'|Q₁}(x π_{s₀}) ∘ L(x̃)`, where `R` and `R'` are the
values at `s₀` of `r_s⁻¹ J_s` and `r'_s⁻¹ J'_s` on `S` and `S'`, extended by zero.

## Notes

- Why the statement holds. By `SplitBCArthurMeasureTransportStatement`
  (hypothesis 1), conjugation
  by `x̃` carries Arthur's measure for `Q, Q'` to that for `Q₁, Q₁'`. Hence
  `L(x̃) ∘ (J_s)_{Q'|Q} = (J'_s)_{Q₁'|Q₁} ∘ L(x̃)` wherever the transported integral
  realizes both sides. For each pair, continuation compares
  the two meromorphic families on the dense open set where both denominators are
  nonzero. It gives no pointwise assertion about arbitrary assignments on
  their zero sets. `FrameWeightTransportStatement` (hypotheses 1 and 2) shows that
  `weightTransport a` carries the weights of `M` cut out by `Q, Q'` onto those of
  `M'` cut out by `Q₁, Q₁'`, and `blockExponent (a ∘ wt) (weightTransport a β) =
  blockExponent wt β`, so `r s Q Q' = r' s Q₁ Q₁'`. Since `K` is compact and `H`
  takes values in the torsion-free discrete group `ℤ^k`, `H` is trivial on the
  Levi components of `Q.P ∩ K`. So `UnramifiedFlatStatement` gives
  `Q.HasFlatExtensions K π_·`. `NormalizedValueConjugationStatement` applies to
  `J` and its literal conjugate `x.conjFamily J`, for which the intertwining
  identity holds at every parameter. The comparison
  `SameLeviFamily.normalizedValue_eq_of_realizesOn` identifies the selected
  normalized value of this conjugate with that of `J'`.
- The statement holds for arbitrary block characters `wt` and pairs `pair`. It
  does not assume that `wt` matches the block valuation (`ExponentsMatch`) or
  that the pairs come from a parameter. Only the transport of the data between
  `M` and `M'` matters.
- Hypothesis 1 cannot be weakened to an arbitrary Weyl lift. For `SL_2 = Sp_2`, the
  representative `x̃ = w · diag(ϖ, ϖ⁻¹)` of the nontrivial Weyl element, with `ϖ`
  a uniformizer, conjugates the upper unipotent group onto the lower one with
  Jacobian `q_F^{±2}` for the self-dual measures. Then the two sides differ by that
  factor.
- `SameLeviFamily.normalizedValue` is a choice; the uniqueness of values on `S`
  (`NormalizedValueUniqueStatement`) makes the statement independent of it.
