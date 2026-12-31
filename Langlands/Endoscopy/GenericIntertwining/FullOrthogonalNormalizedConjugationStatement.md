# Conjugation of Arthur's normalized operators for the full orthogonal group `O_{2m+2}`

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
full orthogonal group `O_{2m+2}` of the quadratic form of discriminant `d`, for
Arthur's measures and normalizing factors, and for representatives that are Tits
matrices of signed permutations in the split coordinates of a square root of `d`.
These representatives include elements of determinant `-1`.

## Statement

`FullOrthogonalNormalizedConjugationStatement.{u, v, w, y} : Prop` quantifies
over a proof `hf` of `FullParabolicStatement`, a p-adic field `F`, `m : ℕ`, `d : Fˣ`, standard flags
`s, t : EvenOrthogonal.StandardFlag m d`, an additive character `ψ`, a
`ψ`-self-dual Haar measure `μF` on `F`, conventions `C : Conventions F E`, a
field `L` of characteristic zero with an `F`-algebra structure and an element
`ρ : L` with `hρ : ρ ^ 2 = algebraMap F L d`, block characters
`wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (stableFlag s)))).length → ClassicalTits.Lattice (m + 1)`,
pairs `pair : Weight (m + 1) → Pair F E` with continuity proofs `cont`, a signed
permutation `a : Signed (m + 1)`, a Weyl lift `x : Lift (std s) (std t)` of the
full orthogonal group `G = ClassicalTits.Even.fullPoints m d`
(`std e = ClassicalTits.Even.fullParabolic hf F e`; module
`Langlands.Endoscopy.Classical.TitsEvenFull`, with the topology of
`Langlands.Endoscopy.Classical.TitsEvenFullTopology`), a subgroup `K` of
`G`, a representation `π` of `M = (std s).M` on a complex vector space `V`,
families `J z` and `J' z`, and a parameter `z₀`. Write

- `S = parabolicsWithLevi std M` and `S' = parabolicsWithLevi std M'`, with
  `M' = (std t).M` (module `Langlands.Endoscopy.GenericIntertwining.LeviChambers`);
- `π_z = unramifiedTwist π (fullOrthogonalBlockValuation hf F s) q_F z`, where
  `q_F` is the residue cardinality of `F`, so that `π_z = π ⊗ q_F^{-⟨z, H(·)⟩}` with
  `H` the valuations of the determinants of the diagonal blocks for the label shape
  of `stableFlag s` (modules
  `Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist` and
  `Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation`);
- `μ = fullOrthogonalArthurMeasure F m d μF`, Arthur's measures on the quotients
  (2.3.7) (module `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure`);
- `r z Q Q' = normalizingFactor std M C (frameWeightData (fullFrame m d ρ hρ)
  (fullLevel s ρ) wt pair cont) z Q Q'`, the normalizing factor of `M`, read
  through the split coordinates `ClassicalTits.Even.fullFrame m d ρ hρ` over `L`
  with the Levi datum `ClassicalTits.Even.fullLevel s ρ`;
- `r' z Q₁ Q₁' = normalizingFactor std M' C (frameWeightData (fullFrame m d ρ hρ)
  (fullLevel t ρ) (fun i => a.act (wt i)) (fun β => pair ((weightTransport a).symm β))
  _) z Q₁ Q₁'`, the normalizing factor of `M'` for the transported data: block
  characters `a ∘ wt` and pairs `pair ∘ (weightTransport a)⁻¹` (modules
  `Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor` and
  `Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData`).

The families are `J z : SameLeviFamily M π_z` and
`J' z : SameLeviFamily M' (x.act π_z)`. The statement asserts that if

1. the frame `fullFrame m d ρ hρ` reads the representative `x.rep` as the Tits
   matrix `ClassicalTits.matrix .even L a`; `a` may change an odd number of signs,
   and then `x.rep` has determinant `-1`;
2. `a.act y ∈ (fullLevel t ρ).splitCenter ↔ y ∈ (fullLevel s ρ).splitCenter` for
   every `y`, that is, `a` carries the split central cocharacters of `M` onto those
   of `M'`;
3. `K` is compact and open and contains `x.rep`;
4. every `g` is `q * k` with `q ∈ Q.P` and `k ∈ K`, for every `Q` in `S`;
5. `π` is admissible and irreducible;
6. `J` is meromorphic on `S` in the compact picture of `K`
   (`SameLeviFamily.MeromorphicOn K S π_· J`) and realizes the same-Levi integrals
   for `μ` on `S` (`SameLeviFamily.RealizesOn S π_· μ J`), on Borel measurable
   spaces (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
7. `J'` satisfies the same two conditions on `S'` for the family `x.act π_z`;

then
`SameLeviFamily.Conjugates x (SameLeviFamily.normalizedValue K S π_· J r z₀)
(SameLeviFamily.normalizedValue K S' (fun z => x.act π_z) J' r' z₀)` (modules
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily` and
`Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`). That is,
for all `Q, Q'` with transports `Q₁ = x̃ Q x̃⁻¹`, `Q₁' = x̃ Q' x̃⁻¹`,
`L(x̃) ∘ R_{Q'|Q}(π_{z₀}) = R'_{Q₁'|Q₁}(x π_{z₀}) ∘ L(x̃)`, where `R` and `R'` are the
values at `z₀` of `r_z⁻¹ J_z` and `r'_z⁻¹ J'_z` on `S` and `S'`, extended by zero.

## Notes

- Why the statement holds. By `FullOrthogonalArthurMeasureTransportStatement`
  (hypothesis 1), conjugation by `x̃` carries Arthur's measure for `Q, Q'` to that for `Q₁, Q₁'`.
  Hence `L(x̃) ∘ (J_z)_{Q'|Q} = (J'_z)_{Q₁'|Q₁} ∘ L(x̃)` wherever the transported
  integral realizes both sides. For each pair, continuation compares
  the two meromorphic families on the dense open set where both denominators are
  nonzero. It gives no pointwise assertion about arbitrary assignments on
  their zero sets. The frame `fullFrame m d ρ hρ` is faithful and every signed permutation is
  valid for the kind `.even`, so `FrameWeightTransportStatement` (hypotheses 1 and
  2) shows that `weightTransport a` carries the weights of `M` cut out by `Q, Q'`
  onto those of `M'` cut out by `Q₁, Q₁'`. With
  `blockExponent (a ∘ wt) (weightTransport a β) = blockExponent wt β` this gives
  `r z Q Q' = r' z Q₁ Q₁'`. Since `K` is compact and `H` takes values in the
  torsion-free discrete group `ℤ^k`, `H` is trivial on the Levi components of
  `Q.P ∩ K`. So `UnramifiedFlatStatement` gives `Q.HasFlatExtensions K π_·`.
  `NormalizedValueConjugationStatement` applies to
  `J` and its literal conjugate `x.conjFamily J`, for which the intertwining
  identity holds at every parameter. The comparison
  `SameLeviFamily.normalizedValue_eq_of_realizesOn` identifies the selected
  normalized value of this conjugate with that of `J'`.
- The statement holds for arbitrary block characters `wt` and pairs `pair`. It
  does not assume that `wt` matches the block valuation (`ExponentsMatch`) or
  that the pairs come from a parameter. Only the transport of the data between
  `M` and `M'` matters.
- The lifts of determinant `-1` are what the full group adds to the case of
  `SO_{2m+2}`.
- `hf` enters only through the standard parabolics `fullParabolic hf F t` and the
  block valuation `fullOrthogonalBlockValuation hf F s`.
- Hypothesis 1 cannot be replaced by an arbitrary Weyl lift. If `h = λ(ϖ)` lies
  in the split centre of `M`, with `λ` a cocharacter and `ϖ` a uniformizer, then
  conjugation by `h` fixes every `Q ∈ S` and the representation `π`. But it
  multiplies Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}` by a power of `q_F`,
  which is not `1` when `λ` pairs nontrivially with the roots of that quotient.
  For the lift of the identity with representative `h`, the two sides of the
  conclusion then differ by that factor.
- `SameLeviFamily.normalizedValue` is a choice; the uniqueness of values on `S`
  (`NormalizedValueUniqueStatement`) makes the statement independent of it.
