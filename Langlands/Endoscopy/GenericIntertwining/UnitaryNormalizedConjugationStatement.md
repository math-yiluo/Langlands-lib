# Conjugation of Arthur's normalized operators for quasi-split unitary groups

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
J_{P'|P}(\pi_\lambda)\) (2.3.8). C. P. Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5, §3.3
("Normalization of local intertwining operators"), pp. 50–51, (3.3.1)–(3.3.4),
normalizes the local intertwining operators of quasi-split unitary groups in
the same way.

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
quasi-split unitary groups, for Arthur's measures and normalizing factors, and
for type `A` Tits representatives of permutations of the absolute coordinates.

## Statement

`UnitaryNormalizedConjugationStatement.{u, v, w, y} : Prop` quantifies over
p-adic fields `F` and `E` with `E/F` quadratic (instances `Algebra F.Carrier
E.Carrier`, `Algebra.IsQuadraticExtension F.Carrier E.Carrier` and
`IsScalarTower (Padic p) F.Carrier E.Carrier`), a family `b : SplitBC.Family`
(the parity of `N = SplitBC.size b n`), `n`, cuts `c, c' : EvenOrthogonal.Cuts n`,
an additive character `ψ` of `F`, a `ψ`-self-dual Haar measure `μF` on `F`,
conventions `C : Conventions F Ω`, block characters
`wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length →
ClassicalTits.Lattice N`, pairs `pair : Weight N → Pair F Ω` with continuity
proofs `cont`, a signed permutation `a : Signed N`, a Weyl lift
`x : Lift (std c) (std c')` of the matrix model `QuasiSplitUnitary.points F E b n`
(`std d = QuasiSplitUnitary.standardParabolic F E b d`), a subgroup `K`, a
representation `π` of `M = (std c).M` on a complex vector space `V`, families
`J s` and `J' s`, and a parameter `s₀`. Write

- `S = parabolicsWithLevi std M` and `S' = parabolicsWithLevi std M'`, with
  `M' = (std c').M` (module `Langlands.Endoscopy.GenericIntertwining.LeviChambers`);
- `π_s = unramifiedTwist π (unitaryBlockValuation F E b c) q_E s`, where `q_E` is the
  residue cardinality of `E`, so that `π_s = π ⊗ q_E^{-⟨s, H(·)⟩}` with `H` the
  normalized orders for `E` of the block determinants (modules
  `Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist` and
  `Langlands.Endoscopy.GenericIntertwining.BlockValuation`);
- `μ = unitaryArthurMeasure F E b n μF`, Arthur's measures on the quotients (2.3.7)
  (module `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasure`);
- `A = ClassicalTits.Unitary.frame F E b n`, the frame reading an element of the
  unitary group as its matrix over `E`, and `M̂ = ClassicalTits.Unitary.level b c`,
  `M̂' = ClassicalTits.Unitary.level b c'` the Levi data of `M` and `M'` (module
  `Langlands.Endoscopy.Classical.TitsUnitary`);
- `r s Q Q' = normalizingFactor std M C (frameWeightData A M̂ wt pair cont) s Q Q'`,
  the normalizing factor of `M`;
- `r' s Q₁ Q₁' = normalizingFactor std M' C (frameWeightData A M̂'
  (fun i => a.act (wt i)) (fun β => pair ((weightTransport a).symm β)) _) s Q₁ Q₁'`,
  the normalizing factor of `M'` for the transported data: block characters
  `a ∘ wt` and pairs `pair ∘ (weightTransport a)⁻¹` (modules
  `Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor` and
  `Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData`).

The families are `J s : SameLeviFamily M π_s` and
`J' s : SameLeviFamily M' (x.act π_s)`. The statement asserts that if

1. `a` changes no signs (`a.valid .linear`), so it is a permutation of the `N`
   absolute coordinates;
2. the frame `A` reads the representative `x.rep` as the type `A` Tits matrix
   `ClassicalTits.matrix .linear E.Carrier a`;
3. `a.act z ∈ M̂'.splitCenter ↔ z ∈ M̂.splitCenter` for every `z`, that is, `a`
   carries the split central cocharacters of `M` onto those of `M'`;
4. `K` is compact and open and contains `x.rep`;
5. every `g` is `q * k` with `q ∈ Q.P` and `k ∈ K`, for every `Q` in `S`;
6. `π` is admissible and irreducible;
7. `J` is meromorphic on `S` in the compact picture of `K`
   (`SameLeviFamily.MeromorphicOn K S π_· J`) and realizes the same-Levi integrals
   for `μ` on `S` (`SameLeviFamily.RealizesOn S π_· μ J`), on Borel measurable
   spaces (module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`);
8. `J'` satisfies the same two conditions on `S'` for the family `x.act π_s`;

then
`SameLeviFamily.Conjugates x (SameLeviFamily.normalizedValue K S π_· J r s₀)
(SameLeviFamily.normalizedValue K S' (fun s => x.act π_s) J' r' s₀)` (modules
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily` and
`Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue`). That is,
for all `Q, Q'` with transports `Q₁ = x̃ Q x̃⁻¹`, `Q₁' = x̃ Q' x̃⁻¹`,
`L(x̃) ∘ R_{Q'|Q}(π_{s₀}) = R'_{Q₁'|Q₁}(x π_{s₀}) ∘ L(x̃)`, where `R` and `R'` are the
values at `s₀` of `r_s⁻¹ J_s` and `r'_s⁻¹ J'_s` on `S` and `S'`, extended by zero.

## Notes

- Why the statement holds. By `UnitaryArthurMeasureTransportStatement`
  (hypothesis 2), conjugation by `x̃` carries Arthur's measure for `Q, Q'` to that
  for `Q₁, Q₁'`. Hence `L(x̃) ∘ (J_s)_{Q'|Q} = (J'_s)_{Q₁'|Q₁} ∘ L(x̃)` wherever the
  transported integral realizes both sides. The integrals converge absolutely on a
  convex set of parameters containing the open sets of hypotheses 7 and 8. The
  identity theorem for the meromorphic families of hypotheses 7 and 8 extends the
  equality to all `s`. `FrameWeightTransportStatement` (hypotheses 1–3; the frame
  `A` is faithful) shows that `weightTransport a` carries the weights of `M` cut out
  by `Q, Q'` onto those of `M'` cut out by `Q₁, Q₁'`. Moreover
  `blockExponent (a ∘ wt) (weightTransport a β) = blockExponent wt β`, so
  `r s Q Q' = r' s Q₁ Q₁'`. Since `K` is compact and `H` takes values in the
  torsion-free discrete group `ℤ^k`, `H` is trivial on the Levi components of
  `Q.P ∩ K`. So `UnramifiedFlatStatement` gives `Q.HasFlatExtensions K π_·`.
  `NormalizedValueConjugationStatement` then gives the conclusion.
- The statement holds for arbitrary block characters `wt` and pairs `pair`. It
  does not assume that `wt` matches the block valuation (`ExponentsMatch`) or
  that the pairs come from a parameter. Only the transport of the data between
  `M` and `M'` matters.
- Hypothesis 2 cannot be weakened to an arbitrary Weyl lift. In `U(1,1)`, the
  lift `w · diag(t, t̄⁻¹)` of the nontrivial Weyl element, with `t ∈ E^×`,
  conjugates the upper unipotent group onto the lower one with Jacobian
  `|N_{E/F}(t)|_F^{±1}` for the self-dual measures. This is not `1` for
  `t` a uniformizer of `E`, and then the two sides differ by that factor.
- Hypothesis 1 is needed. For `a` with sign changes, `ClassicalTits.matrix .linear`
  is still a monomial matrix, but `a.act` negates coordinates. So `a.act` is
  then not the action of `x̃` on cocharacters, and the transported block characters
  and weights are not those of `x π`.
- `SameLeviFamily.normalizedValue` is a choice; the uniqueness of values on `S`
  (`NormalizedValueUniqueStatement`) makes the statement independent of it.
