# The induced character formula on a finite central cover of GL

`Langlands.KazhdanPatterson.KPCoverInducedCharacterFormulaStatement.{u,v}`
states the following local character identity. This module gives the statement
without a proof.

Let \(F\) be a nonarchimedean local field in universe `u`, \(r>0\), and
\(G=\mathrm{GL}_r(F)\). Let \(M\) be the standard Levi for any ordered block
shape `B` of \(r\), and \(P\) its upper block parabolic. Write \(q:\widetilde G\to G\)
for the projection of any central cocycle extension `σ` by `rootsOfUnity n F`
with `LocalSplitData` `D`. Use `D.topology` on the extension and the subspace
topology on \(\widetilde M=q^{-1}(M)\) (`leviPreimage B σ`). The coefficient
group is killed by \(n\) by definition. The hypothesis `(n : F) ≠ 0` is the
one used for the radical splitting in `kpParabolicTriple`. In particular,
in characteristic zero every positive degree is allowed, including degrees
divisible by the residue characteristic. No primitive root is required.

Let \(\tau\) be an admissible smooth complex representation of \(\widetilde M\)
in universe `v`, genuine for the faithful coefficient character \(\varepsilon\).
Let \(\tilde\gamma\) be any lift of a regular semisimple \(\gamma\in G\).
Take `BaseChange.IsLeviClassSystem B γ m`, so the \(m_j\) represent exactly
once the \(M\)-classes in the intersection of the \(G\)-class of \(\gamma\)
with \(M\). Choose \(g_j\in G\) with \(g_j^{-1}\gamma g_j=m_j\), identifying
\(M\) with its image under `B.leviEmbedding F`. Define
\[
  \tilde m_j=s(g_j)^{-1}\tilde\gamma s(g_j),\qquad s=\texttt{sectionMap}\;\sigma.
\]
Projection gives \(m_j\), so \(\tilde m_j\in\widetilde M\). Centrality makes
the expression independent of the lift of \(g_j\). Replacing \(\tilde m_j\)
by \(s(m_j)\) could lose a central factor.

If \(\tau\) has character value \(a_j\) at each \(\tilde m_j\), then its
normalized parabolic induction `kpNormalizedInduction` has character value
\[
  \sum_{j\in\mathrm{Fin}(k)}
  \left|\det_F(1-\operatorname{Ad}(m_j)^{-1}\mid\mathfrak g/\mathfrak m)\right|_F^{-1/2} a_j
\]
at \(\tilde\gamma\). The weight is `BaseChange.relativeDiscriminantWeight`,
with the residue-normalized absolute value. The empty system gives zero.
Both character assertions use `JacquetLanglands.HasCharacterValue`. For each
Haar measure the distribution on test functions supported in some open
neighbourhood of the point equals the indicated scalar times integration.
`isAdmissible_kpNormalizedInduction` supplies admissibility in the conclusion.
Neither representation has to be irreducible.

## Source and generalization

J. Zou, *Local metaplectic correspondence and applications*, Math. Z. **305**
(2023), article 43, §3.1, p. 9 (Weyl discriminants), and §3.3, p. 13
(first equality in the proof of Proposition 3.10 (1)), literature ID
`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`.

For the ambient composition \((r)\), Zou evaluates at \(x^*\) over regular
\(x^n\) on a Kazhdan–Patterson cover, with irreducible inducing data in the
lifting relation. Dividing the first equality by \(\Delta^G(x^n)\) gives
\(\Delta^M(m_j)/\Delta^G(x^n)\). The within-block eigenvalue factors cancel.
Each remaining unordered pair \(\alpha,\beta\) contributes the inverse square
root of \(|(1-\alpha/\beta)(1-\beta/\alpha)|_F\), exactly the contribution of
the two off-block directions to the displayed weight.

The cosets in that sum are the fixed flags. The projection identifies
\(\widetilde G/q^{-1}(P)\) with \(G/P\). A regular semisimple matrix has one
simple summand for each irreducible factor of its characteristic polynomial.
A stable flag amounts to assigning those summands to successive quotients of
the prescribed dimensions. These assignments also classify the Levi classes,
and a basis adapted to the summands gives a representative conjugating into
\(M\). Two such representatives of the same flag differ on the right by an
element of \(M\), since the invariant complements in that flag are unique.
Thus the corresponding lifts give conjugate elements of \(\widetilde M\).

The statement extends this equality to arbitrary lifts and locally split
covers independently of any lifting relation. Its model is
`BaseChange.InducedCharacterFormulaStatement`. A route to the extension is
to adapt the compact-model trace computation of `BaseChange.TwistedVanDijk`
to the full preimage of the integral compact subgroup. For the descent step
of `BaseChange.TwistedLocalDescent`, one can seek to push the constant-term
integrals down along the finite projection by summing test functions on its
fibres. Local splitting permits localization near the specified lifts, and
the radical projects isomorphically. One must still prove the covered trace
identity, control which lifts contribute near each fixed flag, and match the
Haar normalizations in the descent. These extensions are separate from the
linear formula.
