# Proof of `FullOrthogonalArthurDefectProductStatement`

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2
(p. 25) and its proof in Appendix A, §A.6, for Arthur's normalized same-Levi operators
(J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, §2.3) on the full orthogonal group `O_{2m+2}`. The statement and
its notation are described in `FullOrthogonalArthurDefectProductStatement.md`.

## Contents

- `fullOrthogonalArthurDefectProduct_of` derives
  `FullOrthogonalArthurDefectProductStatement.{u, v, w, y}` from
  `ClassicalDefectProductStatement.{u, v, w, u, y}` and
  `FullOrthogonalNormalizedConjugationStatement.{u, v, w, y}`.
- `fullOrthogonalArthurDefectProduct : FullOrthogonalArthurDefectProductStatement.{u, v, w, y}`
  applies it to the proofs `classicalDefectProduct` (module
  `Langlands.Endoscopy.GenericIntertwining.ClassicalDefectProductProof`) and
  `fullOrthogonalNormalizedConjugation` (module
  `Langlands.Endoscopy.GenericIntertwining.FullOrthogonalNormalizedConjugationProof`).

## The proof of the reduction

Write `π_{s₀}` for the unramified twist of `π` at `s₀` by the block valuation
`H = fullOrthogonalBlockValuation hf F f₁`, `std e = fullParabolic hf F e`, `S₁` for
the parabolics with Levi factor `M₁ = (std f₁).M`, and `E = baseExtension F`.

1. **Algebra structures.** The statement fixes the structures
   `PadicClassical.baseAlgebra F F.Carrier` of `F.Carrier` over `E.field` and the
   composite structure of `L` over `E.field` by `letI`, which inlines them. The proof
   introduces them again as local instances, so that `ClassicalDefectProductStatement`
   finds the structure of `L` over `E.field`.
2. **The central hypothesis for `π_{s₀}`.** Apply `unramifiedTwist_eval_neg_one`
   from `Langlands.Endoscopy.GenericIntertwining.ArthurCorrectionProductInputs`
   to the defect cocharacter `x`. It gives `π_{s₀}(g) v = π(g) v` for
   `g = Frame.eval h x (-1)`, since `g ^ 2 = 1` and the block valuation `H`
   takes values in a torsion-free group. The hypothesis `π(g) v = J.torus x • v`
   therefore gives the required scalar action on the twist at this single element.
3. **Multiplicativity at the pullbacks.** `ArthurNormalization.arrow_parabolics` (module
   `Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof`) shows that
   `(std f₁).toLevi`, `r.pullback` and `t.pullback` lie in `S₁`. The hypothesis
   `Rπ.MultiplicativeOn S₁` at these three gives
   `(Rπ r.pullback t.pullback).comp (Rπ (std f₁).toLevi r.pullback) = Rπ (std f₁).toLevi t.pullback`.
4. **Conjugation at the pullbacks.** `FullOrthogonalNormalizedConjugationStatement` is
   applied with the flags `f₁, f₂`, the conventions `N`, the signed permutation `w`, the
   lift `r`, the families `Jπ`, `Jπ'` and the parameter `s₀`. Its normalized values are
   then `Rπ` and `Rπ'`. Its hypotheses are hypotheses of the statement (the Tits reading
   of `r.rep`, `K` compact and open with `r.rep ∈ K` and the decompositions `G = Q K`,
   admissibility and irreducibility of `π`, and the meromorphy and realization of the two
   families), except the transport of split centres
   `w.act z ∈ (fullLevel f₂ ρ).splitCenter ↔ z ∈ (fullLevel f₁ ρ).splitCenter`, which is
   `ClassicalWeight.center_iff` for `(fullLevel f₁ ρ).Relative (fullLevel f₂ ρ) w`, with
   the injectivity of `w.act` (from `Signed.inverse_act_act`) and the invariance of the
   dot product (`Signed.dotProduct_act`). The resulting `SameLeviFamily.Conjugates r Rπ Rπ'`
   is used at `Q = r.pullback`, `Q' = t.pullback`, `Q₁ = (std f₂).toLevi`,
   `Q₁' = s.pullback` with the transports `r.transports_pullback` and
   `q.p.transports_pullback`.
5. **Conclusion.** `ClassicalDefectProductStatement` is applied to `F`, the data
   `C.e`, `C.ε`, `C.system`, `C.μ`, `C.w`, `C.neg`, `C.Φ` of the constants, `E`, `ψ`, the
   levels `fullLevel fᵢ ρ`, the form, `w`, `w'`, the paths and their realizations, `J`,
   `K := L`, `G := fullPoints m d`, the frame `fullFrame m d ρ hρ`, `h`, `q`, the
   representation `π_{s₀}` and the families `Rπ`, `Rπ'`, with steps 2, 3 and 4 as its
   three hypotheses. Its conclusion, with `B = J.factors R C.e C.ε C.system C.μ C.Φ`, is
   the conclusion of the statement.
