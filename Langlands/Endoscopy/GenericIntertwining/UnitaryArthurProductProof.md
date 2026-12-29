# Proof of Proposition 1.7.2 of AGIKMS v3 for Arthur's normalized operators on quasi-split unitary groups

## Statement proved

In `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurProductProof`,
`unitaryArthurProduct` proves `UnitaryArthurProductStatement.{u, v, w, a, y}`
using `unitaryNormalizedConjugation.{u, v, w, y}` and the unitary conjunct of
`classicalModelProduct.{u, v, a, u, w, y}`.

`UnitaryArthurProductStatement` is Proposition 1.7.2 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3 (p. 25, proof in §A.6), on
the matrix model `QuasiSplitUnitary.points F E₀ b n` of the quasi-split unitary
group of a quadratic extension `E₀/F` of p-adic fields, for the normalized Weyl
operators whose same-Levi part is the value at `s₀` of Arthur's normalized family
`r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)` (Arthur 2013, §2.3), given the multiplicativity of
that value on `P(M)`.

## Route

As in AGIKMS §A.6, the product formula for the normalized operators
`κ L(x̃) ∘ R_{x̃⁻¹Ex̃|D}` uses multiplicativity of the same-Levi family
(Arthur, Proposition 2.3.1) and compatibility with conjugation by the Weyl
representatives. `ModelProduct` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductStatement`) asks
for exactly one instance of each.

## The Lean proof

Write `std d = QuasiSplitUnitary.standardParabolic F E₀ b d`,
`π₀ = unramifiedTwist π (unitaryBlockValuation F E₀ b c₁) q_{E₀} s₀` and
`S₁ = parabolicsWithLevi std (std c₁).M`. The proof proceeds in four steps.

1. **Irreducibility of the twist.** `unramifiedTwist π H q s₀` is by definition
   `Langlands.twist (unramifiedCharacter H q s₀) π`, a twist by a character, so
   `FiniteRepresentation.SplitDegree.isIrreducible_twist` (module
   `Langlands.Correspondence.HenniartUnramified.Extension`) turns the
   irreducibility of `π` into that of `π₀`.
2. **Conjugation relation.** The proof applies `unitaryNormalizedConjugation`
   (module `Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationProof`)
   at the extension `E₀/F`, the cuts `c₁, c₂`, the Haar measure `μF`, the
   conventions `N`, the data `wt, pair, cont`, the signed permutation `w`, the
   lift `x := r`, the subgroup `K`, the representation `π`, the families
   `Jπ, Jπ'` and `s₀`. Two of the required facts come from projections of
   the hypotheses of the target.
   - The Tits reading `(Unitary.frame F E₀ b n).read r.rep = matrix .linear E₀.Carrier w`
     is the first component of the hypothesis `(Unitary.frame F E₀ b n).Pinned … w r.rep`
     (`Frame.Pinned`, module `Langlands.Endoscopy.Classical.TitsApplication`).
   - The split-centre equivalence
     `w.act z ∈ (Unitary.level b c₂).splitCenter ↔ z ∈ (Unitary.level b c₁).splitCenter`
     is the field `center` of the first transport `step₁` of the hypothesis
     `ClassicalWeight.Realizes … w w' P x c` (module
     `Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPath`).

   The result is `SameLeviFamily.Conjugates r Rπ Rπ'`, where `Rπ` and `Rπ'`
   are the normalized values of the target.
3. **Members of `P(M)`.** Applying `ArthurNormalization.arrow_parabolics`
   (module `Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof`)
   to `r` gives `(std c₁).toLevi ∈ S₁` and `r.pullback ∈ S₁`. Applying it
   to `t` gives `t.pullback ∈ S₁`. The standard parabolic has conjugating
   element `1`, and the pullbacks use the inverses of the representatives.
4. **Conclusion.** The proof applies the unitary conjunct of
   `classicalModelProduct` (module
   `Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductProof`)
   at `F₀ := F`, the extension `E := baseExtension F` with the algebra
   `PadicClassical.baseAlgebra F F.Carrier` (module
   `Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame`), `E₀`, `b`, `n`,
   `c₁, c₂, c₃`, the model data, the representation `π₀` with step 1,
   the occurrence hypothesis `GLBlocks.Occurs`, and the families `Rπ, Rπ'`.
   The proof supplies both same-Levi identities.
   - The multiplicativity instance
     `(Rπ r.pullback t.pullback).comp (Rπ (std c₁).toLevi r.pullback) = Rπ (std c₁).toLevi t.pullback`
     follows from `Rπ.MultiplicativeOn S₁` at the three members of `S₁` from step 3.
   - The conjugation instance
     `(pr.transports_pullback.left π₀ 1).comp (Rπ r.pullback t.pullback) = (Rπ' (std c₂).toLevi s.pullback).comp (r.transports_pullback.left π₀ 1)`
     follows from step 2 at `Q := r.pullback`, `Q' := t.pullback`,
     `Q₁ := (std c₂).toLevi`, `Q₁' := s.pullback` with the transports
     `r.transports_pullback` and `pr.transports_pullback` (module
     `Langlands.Endoscopy.GenericIntertwining.SameLevi`).

   This gives the normalized operator of `t` as the composite of the normalized
   operators of `r` and `s`, in that order, followed by `pr.cast`.

The admissibility of `π`, the compactness and openness of `K`, `r.rep ∈ K`, the
Iwasawa decompositions and the continuation hypotheses on `Jπ, Jπ'` are used
only in step 2. Step 4 uses the data of the matrix model, the parameter `J`
and the occurrence hypothesis.
