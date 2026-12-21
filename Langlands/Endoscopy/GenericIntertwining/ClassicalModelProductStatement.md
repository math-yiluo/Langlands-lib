# Products of normalized Weyl operators on the p-adic matrix models

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Proposition 1.7.2 (p. 25) and its proof in Appendix A, §A.6 (pp. 151–156).
For Weyl elements \(w_1\colon M_1\to M_2\) and \(w_2\colon M_2\to M_3\), the
proposition states
\[
R_{P_1}(w_2w_1,\pi_\lambda)=R_{P_2}(w_2,w_1\pi_\lambda)\circ R_{P_1}(w_1,\pi_\lambda).
\]
The proof combines the cocycle relation of the left translations
\(\ell(w,\pi_\lambda)=\lambda(w)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee_{w^{-1}P'|P},\psi_F)L(\tilde w)\)
(Lemma A.6.1) with the multiplicativity of the same-Levi operators and their
compatibility with conjugation (Arthur, *The endoscopic classification of
representations*, Proposition 2.3.1; Mok, Proposition 3.3.1).

Only p-adic base fields are covered here; the real and complex cases are
treated separately.

## Statement

`ClassicalModelProductStatement.{u, v, a, l, g, d} : Prop` is the statement of
Proposition 1.7.2 on the matrix models of the quasi-split classical groups over
a p-adic field, for Tits representatives of the Weyl elements. It is built from
the per-frame property `ModelProduct C U L M N D D' D''`.

### The constants

The statement quantifies over a p-adic field `F`, an extension `E` of `F` and a
nontrivial additive character `ψ`, and over
`C : PadicClassical.Constants F E ψ` (module
`Langlands.Endoscopy.GenericIntertwining.PadicScalarData`): a common-closure
local-constant system `(C.e, C.ε, C.system)`, a self-dual measure `C.μ`, a
reciprocity lift `C.w` of \(-1\) and a geometric Frobenius `C.Φ`. These fix the
epsilon factors and the lambda constants of the normalizing scalars. The local
base field of the epsilon factors is `E.field`.

### The four families

The group is defined over a p-adic field `F₀` with an embedding
`[Algebra E.field F₀.Carrier]`; the case of interest is an isomorphism, which
makes `E.field` the base field of the group. The embedding is arbitrary in the
statement. The four conjuncts are:

1. `Sp_{2n}` and `SO_{2n+1}`: the frame `BC.frame F₀ b n` of the split family
   `b`, the levels `BC.level b c` and the standard parabolics
   `SplitBC.standardParabolic F₀ c` of cut sequences `c, c', c'' : Cuts n`;
2. the quasi-split unitary groups: a quadratic extension `E₀` of `F₀` (with
   `IsScalarTower (Padic p) F₀ E₀`), the frame `Unitary.frame F₀ E₀ b n`, the
   levels `Unitary.level b c` and the parabolics
   `QuasiSplitUnitary.standardParabolic F₀ E₀ b c`; `E.field` maps to `E₀`
   through `F₀`;
3. the quasi-split `SO_{2m+2}` of the quadratic form of discriminant `δ`: a
   field `K` of characteristic zero over `F₀` with `ϖ² = δ` in `K`, the frame
   `Even.frame m δ ϖ hϖ` in the split coordinates of `ϖ`, the levels
   `Even.level f ϖ` and the parabolics
   `EvenOrthogonal.MatrixModel.standardParabolic F₀ f` of standard flags
   `f, f', f'' : StandardFlag m δ`;
4. the full orthogonal group `O_{2m+2}` of the same form: the frame
   `Even.fullFrame m δ ϖ hϖ`, the levels `Even.fullLevel f ϖ`, and any
   parabolic decompositions `D, D', D''` of `Even.fullPoints m δ` whose
   parabolic, Levi and unipotent subgroups are `Even.fullP f`, `Even.fullM f`,
   `Even.fullN f` (and likewise for `f'`, `f''`). The topology of `O_{2m+2}` is
   that of module `Langlands.Endoscopy.Classical.TitsEvenFullTopology`.

In each family `E.field` maps to the coefficient field of the frame through
`F₀`.

### The property `ModelProduct`

For a frame `U : Frame k n K G` of a locally compact non-archimedean group `G`,
levels `L, M, N` and parabolic decompositions `D, D', D''` of `G`,
`ModelProduct C U L M N D D' D''` assumes:
- `Form L`, signed transformations `a`, `b` allowed by `U` with
  `L.Relative M a` and `M.Relative N b`, and weight and orbit-sum paths
  satisfying `ClassicalWeight.Realizes L M N a b P x c` and
  `ClassicalFold.Realizes L M N a b A R`;
- a splitting `S : PadicClassical.Splitting F E ψ`, with trivial diagram action
  when `S` is split;
- a continuous Weil–Deligne pair `φ`, a matrix realization `ρ` with weights `ξ`,
  a torus value `τ`, a matrix model `Mo : ClassicalMatrix.Model L P C.w S.sign ρ ξ τ`
  and stability `hs` of every fibre;
- a parameter `J : PadicClassical.Parameter ψ C.w L P` whose pairs are the
  subpairs of `φ` on the fibres, whose pinned action is that of `Mo`, whose
  splitting is `S` and whose torus value is `τ`;
- lifts `r : Lift D D'`, `s : Lift D' D''`, `t : Lift D D''` whose
  representatives are the Tits representatives of `a`, `b` and `b ∘ a`
  (`U.Pinned L M D D' a r.rep`, `U.Pinned M N D' D'' b s.rep`,
  `U.Pinned L N D D'' (b.comp a) t.rep`, module
  `Langlands.Endoscopy.Classical.TitsApplication`), and any
  `pr : LiftProduct r s t`;
- an irreducible representation `π` of `D.M` on a complex vector space with
  the occurrences `GLBlocks.Occurs p L E.field U D τ π` of its GL blocks;
- same-Levi families `Rπ : SameLeviFamily D.M π` and
  `Rπ' : SameLeviFamily D'.M (r.act π)` satisfying
  `(Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback`,
  that is
  \(R_{\tilde t^{-1}D''\tilde t|\tilde r^{-1}D'\tilde r}(\pi)\circ
  R_{\tilde r^{-1}D'\tilde r|D}(\pi)=R_{\tilde t^{-1}D''\tilde t|D}(\pi)\), and
  `(pr.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
  (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1)`, that is
  \(L(\tilde r)\circ R_{\tilde t^{-1}D''\tilde t|\tilde r^{-1}D'\tilde r}(\pi)
  =R'_{\tilde s^{-1}D''\tilde s|D'}(r\pi)\circ L(\tilde r)\).

With `B := J.factors R C.e C.ε C.system C.μ C.Φ`, it concludes the equality of
intertwining maps from `D.ind π` to `D''.ind (t.act π)`:
\[
\texttt{t.normalizedOperator}\ \pi\ R_\pi\ B_{\mathrm{direct}}
=\mathrm{cast}\circ\texttt{s.normalizedOperator}\ (r\pi)\ R'_\pi\ B_{\mathrm{second}}
\circ\texttt{r.normalizedOperator}\ \pi\ R_\pi\ B_{\mathrm{first}},
\]
where `cast` is `D''.map (pr.cast π)`, which identifies the induced spaces of
`s.act (r.act π)` and `t.act π` without changing values, and
`x.normalizedOperator π R κ` is \(\kappa\,L(\tilde x)\circ R_{\tilde x^{-1}E\tilde x|D}(\pi)\)
(module `Langlands.Endoscopy.GenericIntertwining.LeftNormalized`).

## Notes

- Compared with `ClassicalProductStatement` (module
  `Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement`), the
  frame, the levels and the parabolics are those of the actual matrix models.
  The statement assumes neither a realization of `L` over `E.field` nor a
  `ClassicalTits.Correction`. The lifts are only required to have the Tits
  representatives, and the product relation `pr` is arbitrary. The cocycle of
  the representatives belongs to the matrix models: it is the subject of
  `ClassicalTits.ApplicationStatement` and `ClassicalTits.Even.ApplicationStatement`. The
  central character comparison of `ClassicalProductStatement` is replaced by
  the GL-block occurrences, from which `PadicParameterRealizationStatement`
  derives it.
- The parameter `J` and the model `Mo` are hypotheses. The statement holds for
  every such `J`, not only for the L-parameter of `π`. The scalars `B.first`,
  `B.second`, `B.direct` are the factors
  \(\lambda(w)^{-1}\epsilon(1/2,\pi_\lambda,\rho^\vee,\psi_F)\) of the source
  when `J` comes from the L-parameter of `π`.
- The two same-Levi hypotheses are the instances of the Arthur–Mok relations
  that the §A.6 computation uses; this statement does not prove them. A
  `LeviParabolic D.M` is any semidirect decomposition \(P=D.M\ltimes N\) with
  \(N\) closed, so the hypotheses are stated for these instances only, not as
  `SameLeviFamily.Multiplicative` over all decompositions. In this form the
  statement is a reduction of Proposition 1.7.2 to these two relations.
- The statement concerns one representation `π`, that is, one value of the
  parameter \(\lambda\).
