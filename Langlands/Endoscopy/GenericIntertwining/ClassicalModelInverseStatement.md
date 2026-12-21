# The inverse law for normalized Weyl operators on the p-adic matrix models

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25):
\[
R_P(w'w,\pi_\lambda)=R_{P'}(w',w\pi_\lambda)\circ R_P(w,\pi_\lambda)
\]
for \(w\in W(M^\circ,M'^\circ)\) and \(w'\in W(M'^\circ,M''^\circ)\), with its
proof in Appendix A, §A.6 (pp. 151–156). The source does not state the inverse
law separately. It is the case \(M''=M\), \(P''=P\), \(w'=w^{-1}\) of the
proposition, together with \(R_P(1,\pi_\lambda)=1\):
\[
R_{P'}(w^{-1},w\pi_\lambda)\circ R_P(w,\pi_\lambda)=1 .
\]

Only p-adic base fields are covered here; the real and complex cases are
treated separately.

## Statement

`ClassicalModelInverseStatement.{u, v, a, l, g, d} : Prop` is this inverse law
on the matrix models of the quasi-split classical groups over a p-adic field,
for Tits representatives of the Weyl elements. It is built from the per-frame
property `ModelInverse C U L M D D'`.

### The constants and the four families

The constants `C : PadicClassical.Constants F E ψ` and the four families are
those of `ClassicalModelProductStatement` (module
`Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductStatement`), with
two levels and two parabolics instead of three:

1. `Sp_{2n}` and `SO_{2n+1}`: `BC.frame F₀ b n`, the levels `BC.level b c`,
   `BC.level b c'` and the parabolics `SplitBC.standardParabolic F₀ c`,
   `SplitBC.standardParabolic F₀ c'` for `c, c' : Cuts n`;
2. the quasi-split unitary groups: `Unitary.frame F₀ E₀ b n`, the levels
   `Unitary.level b c`, `Unitary.level b c'` and the parabolics
   `QuasiSplitUnitary.standardParabolic F₀ E₀ b c`, `… c'`;
3. the quasi-split `SO_{2m+2}`: `Even.frame m δ ϖ hϖ`, the levels
   `Even.level f ϖ`, `Even.level f' ϖ` and the parabolics
   `EvenOrthogonal.MatrixModel.standardParabolic F₀ f`, `… f'` for
   `f, f' : StandardFlag m δ`;
4. the full `O_{2m+2}`: `Even.fullFrame m δ ϖ hϖ`, the levels
   `Even.fullLevel f ϖ`, `Even.fullLevel f' ϖ`, and any parabolic
   decompositions `D, D'` of `Even.fullPoints m δ` whose parabolic, Levi and
   unipotent subgroups are `Even.fullP f`, `Even.fullM f`, `Even.fullN f` and
   `Even.fullP f'`, `Even.fullM f'`, `Even.fullN f'`.

In each family the embedding `[Algebra E.field F₀.Carrier]` is arbitrary, and
`E.field` maps to the coefficient field of the frame through `F₀`.

### The property `ModelInverse`

For a frame `U : Frame k n K G`, levels `L, M` and parabolic decompositions
`D, D'` of `G`, `ModelInverse C U L M D D'` assumes:
- `Form L`, signed transformations `a`, `b` allowed by `U` with
  `L.Relative M a`, `M.Relative L b` and
  `b.comp a = ⟨Equiv.refl (Fin n), fun _ => false⟩` (the identity signed
  permutation), and weight and orbit-sum paths satisfying
  `ClassicalWeight.Realizes L M L a b P x c` and
  `ClassicalFold.Realizes L M L a b A R`;
- the splitting `S`, the continuous Weil–Deligne pair `φ`, its matrix
  realization `ρ` with weights `ξ`, the torus value `τ`, the matrix model
  `Mo`, the stability `hs` and the parameter
  `J : PadicClassical.Parameter ψ C.w L P` with the same four compatibilities
  as in `ModelProduct`;
- lifts `r : Lift D D'` and `s : Lift D' D` whose representatives are the Tits
  representatives of `a` and `b` (`U.Pinned L M D D' a r.rep`,
  `U.Pinned M L D' D b s.rep`), a lift `t : Lift D D` with `t.rep = 1`, and
  any `pr : LiftProduct r s t`, that is \(1=\tilde s\tilde r z\) with \(z\)
  central in `D.M`;
- an irreducible representation `π` of `D.M` with the GL-block occurrences
  `GLBlocks.Occurs p L E.field U D τ π`;
- same-Levi families `Rπ : SameLeviFamily D.M π` and
  `Rπ' : SameLeviFamily D'.M (r.act π)` satisfying the two instances of
  `ModelProduct` with `D'' = D`:
  `(Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback`
  and
  `(pr.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
  (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1)`,
  and in addition `Rπ D.toLevi D.toLevi f = f` for every section `f` of
  `D.ind π` (\(R_{D|D}(\pi)=1\)).

With `B := J.factors R C.e C.ε C.system C.μ C.Φ`, it concludes, for every
section `f` of `D.ind π` and every `y : G`,
\[
\bigl(\texttt{s.normalizedOperator}\ (r\pi)\ R'_\pi\ B_{\mathrm{second}}
\,(\texttt{r.normalizedOperator}\ \pi\ R_\pi\ B_{\mathrm{first}}\ f)\bigr)(y)=f(y),
\]
written with `D.eval (s.act (r.act π))` on the left and `D.eval π` on the
right. The two induced spaces are compared by values because `s.act (r.act π)`
and `π` are representations of `D.M` on the same space `V` that agree since
\(z\) is central in `D.M`, but are not equal by definition.

## Notes

- This is the case `N = L`, `D'' = D`, \(b\circ a=1\) of `ModelProduct`, with
  the identity lift `t` in place of a Tits representative of \(b\circ a\). The
  scalar `B.direct` of `ModelProduct` does not appear: it is the multiplier of
  the roots `β` of `P.P₁` with `-P.w₂ (P.w₁ β)` in `P.P₃`
  (`LiftScalar.Path.direct`, and likewise for the reduced path), and a path with
  `P.P₃ = P.P₁` whose composite `P.w₂ ∘ P.w₁` is the identity has no such roots,
  since `P.P₁` and `-P.P₁` are disjoint; then `B.direct = 1`. The operator of
  `t` with scalar \(1\) is the identity (`NormalizedIdentityOnStatement`), so
  the statement says \(R(w^{-1},w\pi)\circ R(w,\pi)=R(1,\pi)=1\).
- The identity specialization \(R_P(1,\pi)=1\) is
  `NormalizedIdentityOnStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.NormalizedIdentityOnStatement`); it
  needs no input from the matrix models.
- As in `ModelProduct`, the same-Levi hypotheses are instances of the
  Arthur–Mok relations that the statement does not prove, so the statement is a
  reduction of the inverse law to them. It concerns one representation `π`, that
  is, one value of the parameter \(\lambda\).
