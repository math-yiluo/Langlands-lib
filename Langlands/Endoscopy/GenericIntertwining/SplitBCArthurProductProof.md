# Proof of the product law for Arthur's normalized operators on `Sp_{2n}` and `SO_{2n+1}`

The theorem `splitBCArthurProduct` proves
`SplitBCArthurProductStatement.{u, v, a, y}` from the module
`Langlands.Endoscopy.GenericIntertwining.SplitBCArthurProductStatement`. This is
Proposition 1.7.2 of AGIKMS v3 on the matrix models `SplitBC.points b n F` of
`Sp_{2n}` and `SO_{2n+1}` over a p-adic field `F`, for the normalized Weyl
operators whose same-Levi part is the value at `s₀` of Arthur's normalized family
\(r_{Q'|Q}(s)^{-1}J_{Q'|Q}(\pi_s)\), given its multiplicativity on `P(M₁)`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in Appendix A, §A.6 (pp. 151–156). The
proof there uses two properties of the same-Levi operators, namely the
multiplicativity \(R_{P''|P}=R_{P''|P'}\circ R_{P'|P}\) and the compatibility
\(L(\tilde w_1)\circ R_{Q'|Q}(\pi)=R_{\tilde w_1Q'\tilde w_1^{-1}|\tilde w_1Q\tilde w_1^{-1}}(w_1\pi)\circ L(\tilde w_1)\)
of J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013),
Proposition 2.3.1. `ModelProduct` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductStatement`)
takes one instance of each as hypotheses. The reduction `splitBCArthurProduct_of`
supplies them from the multiplicativity assumption and the conjugation theorem.

## Proof

Write `std d = SplitBC.standardParabolic F d`, `M₁ = (std c₁).M`,
`S₁ = parabolicsWithLevi std M₁` and `π_{s₀}` for the twist
`unramifiedTwist π (splitBCBlockValuation F b c₁) q_F s₀`. The reduction introduces
the data of the statement and uses `PadicClassical.baseAlgebra F F.Carrier`
as a local instance.

1. Irreducibility of `π_{s₀}`. `unramifiedTwist π H q s₀` is the twist of `π` by
   the character `unramifiedCharacter H q s₀`, so `isIrreducible_twist`
   (module `Langlands.Correspondence.HenniartUnramified.Extension`) turns the
   irreducibility of `π` into that of `π_{s₀}`.
2. The three parabolics lie in `S₁`. The private lemma
   `toLevi_mem_parabolicsWithLevi` gives `(std c₁).toLevi ∈ S₁` with witness
   `g = 1` (each of the three conjugates is the subgroup itself, by `ext` and
   `simp`). The private lemma `pullback_mem_parabolicsWithLevi` gives
   `x.pullback ∈ parabolicsWithLevi std (std i).M` for every
   `x : Lift (std i) (std j)`, with witness `g = x̃⁻¹`. The Levi condition is
   `conjugateSubgroup_eq` applied to `Lift.levi_iff`, and the parabolic and
   radical conditions hold by definition of `Lift.pullback`. It applies to
   `r` and `t`.
3. Multiplicativity instance. The hypothesis `Rπ.MultiplicativeOn S₁` at
   `(std c₁).toLevi`, `r.pullback`, `t.pullback` (step 2) is
   `(Rπ r.pullback t.pullback).comp (Rπ (std c₁).toLevi r.pullback) =
   Rπ (std c₁).toLevi t.pullback`.
4. Conjugation instance. `SplitBCNormalizedConjugationStatement` is applied at
   the cuts `c₁, c₂`, the measure `μF`, the conventions `N`, the data `wt`,
   `pair`, `cont`, the signed permutation `w`, the lift `r`, the subgroup `K`,
   `π`, the families `Jπ`, `Jπ'` and `s₀`. The proof supplies three groups of hypotheses.
   - The Tits reading `(BC.frame F b n).read r.rep = matrix (BC.kind b) F.Carrier w`
     is the first component of the hypothesis `(BC.frame F b n).Pinned … w r.rep`.
   - The equivalence `w.act z ∈ (BC.level b c₂).splitCenter ↔ z ∈ (BC.level b c₁).splitCenter`
     follows from `(BC.level b c₁).Relative (BC.level b c₂) w` by the private lemma
     `act_mem_splitCenter_iff`. Membership in `splitCenter` is invariance under
     the Galois action together with orthogonality to the positive roots of the
     Levi datum. `Relative` intertwines the two Galois actions through `w.act`
     and maps the positive roots onto each other. The action `w.act` is injective
     (`Coroot.act_injective`) and preserves the dot product
     (`Signed.dotProduct_act`).
   - The statement supplies compactness and openness of `K`, `r.rep ∈ K`, the decompositions
     `G = Q.P K` for `Q ∈ S₁`, admissibility and irreducibility of `π`, and the
     meromorphy and realization hypotheses on `Jπ` and `Jπ'`.

   Its conclusion, `SameLeviFamily.Conjugates r Rπ Rπ'`, taken at
   `Q = r.pullback`, `Q' = t.pullback`, `Q₁ = (std c₂).toLevi`,
   `Q₁' = s.pullback` with the transports `r.transports_pullback` and
   `pr.transports_pullback`, is
   `(pr.transports_pullback.left π_{s₀} 1).comp (Rπ r.pullback t.pullback) =
   (Rπ' (std c₂).toLevi s.pullback).comp (r.transports_pullback.left π_{s₀} 1)`.
5. Conclusion. The first conjunct of `ClassicalModelProductStatement`
   (universes `u, v, a, u, u, y`), at `F`, `E = baseExtension F`, `ψ`, `C` and
   `F₀ = F`, gives `ModelProduct C (BC.frame F b n) (BC.level b c₁)
   (BC.level b c₂) (BC.level b c₃) (std c₁) (std c₂) (std c₃)`. It is applied to
   the data and hypotheses of the statement, the representation `π_{s₀}` with
   step 1 and the occurrence hypothesis, the families `Rπ`, `Rπ'`, and the two
   instances of steps 3 and 4. Its conclusion is the conclusion of the
   statement.

Finally, `splitBCArthurProduct` applies `splitBCArthurProduct_of` to
`classicalModelProduct.{u,v,a,u,u,y}` and `splitBCNormalizedConjugation.{u,v,y}`.
The first specialization uses the base field itself for the split model and
universe `y` for the representation space. The four universes `u`, `v`, `a` and
`y` remain independent.
