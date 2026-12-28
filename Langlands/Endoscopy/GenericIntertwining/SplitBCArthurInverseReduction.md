# Inverses of Arthur's normalized operators on `Sp_{2n}`, `SO_{2n+1}`: the reduction

The module `Langlands.Endoscopy.GenericIntertwining.SplitBCArthurInverseReduction`
proves the theorem
```
splitBCArthurInverse_of_inputs
    (inv : ClassicalModelInverseStatement.{u,v,a,u,u,y})
    (conj : SplitBCNormalizedConjugationStatement.{u,v,y}) :
    SplitBCArthurInverseStatement.{u,v,a,y}
```
That is, the inverse specialization \(w_2=w_1^{-1}\) of Proposition 1.7.2 of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504v3), for Arthur's normalized same-Levi
operators on the p-adic matrix models of `Sp_{2n}` and `SO_{2n+1}`, follows from two
statements:

- `ClassicalModelInverseStatement`: the inverse law on the p-adic matrix models, for any
  same-Levi families satisfying the multiplicativity instance, the conjugation instance
  and `R_{D|D} = 1` that `ModelInverse` lists;
- `SplitBCNormalizedConjugationStatement`: Arthur's normalized values at `s₀` on `P(M)`
  and `P(M')` are compatible with conjugation by a Tits lift lying in `K`
  (`SameLeviFamily.Conjugates`).

In `ClassicalModelInverseStatement.{u,v,a,l,g,d}` the universe `l` of the field `F₀`
(and of the matrix group over it) is `u`, the universe of `F`; the universe `g`, which only
the other three families use, is also `u`; and the universe `d` of the inducing space is
the universe `y` of the target.

## Three auxiliary lemmas

The module proves three private lemmas.

- `toLevi_mem_parabolicsWithLevi std i`: a standard parabolic `std i`, regarded as a
  decomposition with its own Levi factor (`Parabolic.toLevi`), lies in
  `parabolicsWithLevi std (std i).M`. The witness is the index `i` with `g = 1`. Each of
  the three conjugation identities follows from `conjugateSubgroup_eq` and `simp`.
- `Lift.pullback_mem_parabolicsWithLevi std x`: for a Weyl lift `x : Lift D (std j)`, the
  pullback `x.pullback` (the decomposition `x̃⁻¹ (std j) x̃` with Levi factor `D.M`) lies in
  `parabolicsWithLevi std D.M`. The witness is the index `j` with `g = x̃⁻¹`. The Levi
  identity `x̃⁻¹ (std j).M x̃ = D.M` is `conjugateSubgroup_eq x̃⁻¹ x.levi_iff`. The
  parabolic and radical identities hold by definition of `Lift.pullback`.
- `Levi.act_mem_splitCenter_iff h z`: if `w` is relative from `L` to `M`
  (`L.Relative M w`), then `w.act z ∈ M.splitCenter ↔ z ∈ L.splitCenter`. Membership in
  `splitCenter` means being fixed by the Galois action and orthogonal to the positive
  Levi coroots `pos`. `Relative` gives `w ∘ L.galois = M.galois ∘ w` and
  `M.pos = w(L.pos)`. Fixedness transfers through the first identity and the injectivity
  of `w.act` (`Coroot.act_injective`). Orthogonality transfers through the second
  identity and the invariance of the dot product under `w` (`Signed.dotProduct_act`).

## The proof

After introducing the data and hypotheses of `SplitBCArthurInverseStatement`, write
`D = std c₁`, `D' = std c₂`, `π_{s₀}` for the unramified twist at `s₀`, and
`S₁ = parabolicsWithLevi std D.M`. The proof follows four steps.

1. `π_{s₀}` is irreducible. `unramifiedTwist π H q s₀` is the twist of `π` by the
   character `unramifiedCharacter H q s₀`, so `isIrreducible_twist` (module
   `Langlands.Correspondence.HenniartUnramified.Extension`) applies to the irreducible
   `π`.
2. `D.toLevi`, `r.pullback` and `t.pullback` lie in `S₁`. The first follows from
   `toLevi_mem_parabolicsWithLevi`, the other two from `Lift.pullback_mem_parabolicsWithLevi`
   applied to `r : Lift D D'` and `t : Lift D D`.
3. `conj` is applied at `F`, `b`, `n`, `c = c₁`, `c' = c₂`, `μF`, the conventions `N`, the
   data `wt`, `pair`, `cont`, the signed permutation `a = w`, the lift `x = r`, `K`, `π`,
   `Jπ`, `Jπ'` and `s₀`. Its Tits hypothesis
   `(BC.frame F b n).read r.rep = matrix (BC.kind b) F.Carrier w` is the first component of
   the hypothesis `(BC.frame F b n).Pinned … w r.rep`. Its split-centre hypothesis is
   `Levi.act_mem_splitCenter_iff` applied to `(BC.level b c₁).Relative (BC.level b c₂) w`.
   Its other hypotheses (compactness and openness of `K`, `r.rep ∈ K`, the Iwasawa
   decompositions on `S₁`, admissibility and irreducibility of `π`, and meromorphy and
   realization of `Jπ` and `Jπ'`) are hypotheses of the target. The normalized values
   that `conj` concerns are, by definition, the values `Rπ` and `Rπ'` of the target. So
   the result is `SameLeviFamily.Conjugates r Rπ Rπ'`.
4. The first conjunct of `inv` is applied at `F₀ = F`, with `E = baseExtension F` and the
   algebra `PadicClassical.baseAlgebra F F.Carrier` passed explicitly, to `b`, `n`, `c₁`,
   `c₂`. This gives
   `ModelInverse C (BC.frame F b n) (BC.level b c₁) (BC.level b c₂) D D'`. That statement
   is applied to:
   - the model and parameter data and the lifts `r`, `s`, `t` with `pr : LiftProduct r s t`,
     all taken from the target;
   - `π_{s₀}` with its irreducibility from step 1, and the GL-block occurrences;
   - the families `Rπ` and `Rπ'`, with three same-Levi instances:
     - multiplicativity
       `(Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback`,
       which is `Rπ.MultiplicativeOn S₁` at `D.toLevi`, `r.pullback` and `t.pullback`,
       members of `S₁` by step 2;
     - the identity `Rπ D.toLevi D.toLevi f = f`, which is hypothesis 6 of the target at
       `D.toLevi ∈ S₁`;
     - the conjugation identity
       `(pr.transports_pullback.left π_{s₀} 1).comp (Rπ r.pullback t.pullback) =
       (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π_{s₀} 1)`, which is
       step 3 at `Q = r.pullback`, `Q' = t.pullback`, `Q₁ = D'.toLevi`, `Q₁' = s.pullback`,
       with the transports `r.transports_pullback` and `pr.transports_pullback`.

   Evaluating the result at the section `f` and the point `y` gives the conclusion of the
   target, with `B = J.factors R C.e C.ε C.system C.μ C.Φ`.

Only p-adic base fields are covered.
