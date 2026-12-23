# Products of normalized Weyl operators with the central character tested at the defect

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in Appendix A, §A.6 (pp. 151–156):
for Weyl elements \(w_1\colon M_1\to M_2\) and \(w_2\colon M_2\to M_3\),
\[
R_{P_1}(w_2w_1,\pi_\lambda)=R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda).
\]
In the proof of the cocycle relation of the operators
\(\ell(w,\pi_\lambda)=\lambda(w)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee,\psi_F)L(\tilde w)\)
(Lemma A.6.1), the Tits representatives satisfy
\(\tilde w_2\tilde w_1=\widetilde{w_2w_1}\cdot z(w_2,w_1)\) with
\(z(w_2,w_1)\) in the centre of \(M_1\), so that
\(L(\widetilde{w_2w_1})=\omega_{\pi_\lambda}(z(w_2,w_1))\,L(\tilde w_2)\circ L(\tilde w_1)\);
the proof then evaluates the single value \(\omega_{\pi_\lambda}(z(w_2,w_1))\)
of the central character.

## Statement

`ClassicalDefectProductStatement.{u, v, l, g, d} : Prop` has the data,
hypotheses and conclusion of `ClassicalProductStatement` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement`), except
for the central character comparison:

- a p-adic field `F` with a common-closure local-constant system `(e, ε, hε)`,
  an extension `E`, a nontrivial additive character `ψ`, a self-dual measure
  `μ`, a reciprocity lift `w` of \(-1\) and a geometric Frobenius `Φ`;
- a classical diagram `L` of kind `k` and rank `n` with `Form L`, Levi
  diagrams `M`, `N`, signed transformations `a`, `b`, a weight path `P` with
  split central cocharacters `x` and `c` satisfying `ClassicalWeight.Realizes`
  (so `x = defect k a b`, the sum of the returning coroots), and orbit-sum
  paths `A`, `R` satisfying `ClassicalFold.Realizes`;
- parameter data `J : PadicClassical.Parameter ψ w L P`;
- a group `G` with a frame `U` realizing `L` at the parabolic decomposition
  `D` over `E.field` (`h`), Weyl lifts `r : Lift D D'`, `s : Lift D' D''`,
  `t : Lift D D''`, and a Tits correction
  `q : ClassicalTits.Correction h a b r s t` (module
  `Langlands.Endoscopy.Classical.TitsProduct`), whose field `q.p` is a
  `LiftProduct r s t` with `q.p.z⁻¹ = Frame.eval h x (-1)`;
- a representation `π` of `D.M` on a complex vector space `V` and same-Levi
  families `Rπ : SameLeviFamily D.M π`, `Rπ' : SameLeviFamily D'.M (r.act π)`
  (module `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`).

The statement assumes:

1. `π (Frame.eval h x (-1)) v = J.torus x • v` for every `v ∈ V`: the element
   `x(-1)` of the split centre acts on `V` by the scalar `J.torus x`;
2. `(Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback`;
3. `(q.p.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
   (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1)`.

With `B := J.factors R e ε hε μ Φ` it concludes
```
t.normalizedOperator π Rπ B.direct =
  (D''.map (q.p.cast π)).comp
    ((s.normalizedOperator (r.act π) Rπ' B.second).comp
      (r.normalizedOperator π Rπ B.first))
```
as intertwining maps from `D.ind π` to `D''.ind (t.act π)`. Hypotheses 2 and
3 and the conclusion are those of `ClassicalProductStatement`; see its page for
their meaning.

## Notes

- `ClassicalProductStatement` assumes hypothesis 1 for every split central
  cocharacter `y` of `L`. This statement assumes it only at `y = x`, so it
  implies `ClassicalProductStatement`. Since `x` is determined by `a` and `b`,
  hypothesis 1 is one scalar identity for the element \(z^{-1}=x(-1)\).
- In `PadicClassicalStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.PadicClassical`) and
  `PadicLeftCocycleStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.PadicLeftCocycle`) the central
  comparison is likewise assumed on the whole split centre; this file states
  the product formula with the weaker hypothesis and does not prove it.
- The weaker hypothesis is meant for the cases where the scalar identity is
  checked only on part of the split centre, such as Levi subgroups of the full
  orthogonal group `O_{2m+2}` with a split `O_2` factor, where only split
  central cocharacters with last coordinate zero are tested.
  `EvenExtendedDefectStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.EvenExtendedDefect`) states that
  the defect of full relative elements on an extended Levi level has last
  coordinate zero.
- The statement concerns one representation `π`, that is, one value of the
  parameter \(\lambda\). Only p-adic base fields are covered; the real and
  complex cases are treated separately.
