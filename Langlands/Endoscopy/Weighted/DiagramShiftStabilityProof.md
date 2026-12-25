# The geometric orbit of a central shift: proof

Module `Langlands.Endoscopy.Weighted.DiagramShiftStabilityProof` proves
`Langlands.Endoscopy.Weighted.DiagramShiftStabilityStatement` (module
`Langlands.Endoscopy.Weighted.DiagramShiftStability`) as the theorem
`Langlands.Endoscopy.Weighted.diagramShiftStability`.

The argument is the one sketched with the statement, after Waldspurger, *A propos du
lemme fondamental pondéré tordu*, §§5.3–5.4: the barred class has a single
Galois-stable Weyl orbit; the shift by the rational central vector \(Z_K\) commutes
with conjugation; and the torus comparison at the identity identifies the image of
the full barred toral point in the Lie algebra of \(M\).

Notation: \(t_0\) is the barred endoscopic point `L.barredPoint u v`,
\(P_0\) is the toral vector `vec p.pin (I.point t₀)` in the geometric Lie algebra of
\(p\), \(V_1\) is `vec n.pin (D.point u v w)` in that of \(n\), and
\(\varphi = f\) on \(K\)-points (`n.group.affinePointsTarget f`), so that
\(N = \varphi(n(K))\). `Ad` is `adjoint`, `df` is `Lie.targetMapLinear f K`, and
`σ X` for \(\sigma\in\operatorname{Aut}(K/F)\) is `lieKernelMapLinear _ σ.toAlgHom X`.

## Helper lemma

`DiagramShiftStabilityProof.affineMap_target`: for a homomorphism of group schemes
\(f : G\to H\) and an algebra map \(A\to B\), change of coefficients of a point
commutes with postcomposition by \(f\). Both sides are the same composite of
morphisms after unfolding `Lie.affineMap_apply`.

## Inputs

1. *Centrality of \(Z\).* The Library theorem `diagramLeviShift` (proof of
   `DiagramLeviShiftStatement`) shows that \(Z\) satisfies
   `IsDiagramCentralLie n.pin (D.center.baseChange K w) Z`: it is the central vector
   of the coordinate \(w\), and it is fixed by `Ad` of every \(K\)-point of \(n\).
2. *The barred class.* The Library theorem `diagramInnerClass` (proof of
   `DiagramInnerClassStatement`) gives the formula for the toral point of
   \(D\) (`hpoint`) and, since \(U\) is nonempty, that `I.point t₀` is a fixed toral
   class: `IsFixedToralClass p.pin (I.point t₀)`.
3. *The shifted vector.* Rewriting with `DiagramLeviShiftProof.liePoint_eq`,
   `diagramLiePoint`, `DiagramLeviCoverProof.vec_torus` and
   `DiagramLieCoverClass.central_eq` gives
   \[ V_1 = d(D.f)(P_0) + Z_K = \texttt{D.geometricShift Z P₀}. \]
4. *Torus transport.* The Library theorem `diagramToralTransport` (proof of
   `DiagramToralTransportStatement`) at the second coordinates of \((u,v,w)\) shows
   that the image of the full barred toral point is a singleton, so it is
   \(\{Z_0\}\); at the identity of the lattice transport and with the hypothesis on
   \(N\), it gives \(c\in n(K)\) with \(\operatorname{Ad}(\varphi(c))Z_0 = df(V_1)\).

## Conjugation lemmas inside the proof

- *Toral representatives.* If \(U\) meets the stable class of \(t\) and \(X'\) is a
  toral representative of `I.point t`, then \(\operatorname{Ad}(q)X' = P_0\) for some
  \(q\in p(K)\). The stable orbits agree by `StableToralClassProof.orbit_eq_of_mem`,
  `DiagramInnerClassProof.orbit_point` transports this to the Weyl orbits of the
  inner points, and `StableToralClassProof.conj_of_orbit_eq` gives \(q\).
- *Galois conjugates.* For every \(\sigma\) there is \(q\in p(K)\) with
  \(\operatorname{Ad}(q)(\sigma P_0) = P_0\), by
  `StableToralClassProof.galois_conj_of_fixed` applied to the fixed class of input 2.
- *Shift of a conjugate.* If \(\operatorname{Ad}(q)X' = P_0\) then
  \[ \texttt{D.geometricShift Z X'} = \operatorname{Ad}(D.f(q^{-1}))V_1 . \]
  Indeed \(X' = \operatorname{Ad}(q^{-1})P_0\) (`StableToralClassProof.adjoint_inv_apply`),
  \(d(D.f)\) intertwines the adjoint actions (`DiagramLieCoverClass.adjoint_target`),
  and \(Z_K\) is fixed by \(\operatorname{Ad}(D.f(q^{-1}))\) by input 1.

## The orbit

- \(\subseteq\): an element of `D.geometricOrbit` has the form
  \(df(\operatorname{Ad}(r)(\texttt{D.geometricShift Z X'}))\) with \(X'\) a toral
  representative as above. With \(q\) from the first conjugation lemma, the shift
  lemma, `lieKernelHomLinear_adjoint` and `StableToralClassProof.adjoint_mul_apply`
  rewrite it as \(\operatorname{Ad}(\varphi(r\,D.f(q^{-1}))\,\varphi(c))Z_0\), an
  element of \(N\cdot Z_0\).
- \(\supseteq\): given \(\varphi(b)\cdot Z_0\), take \(t = t_0\) (any member of the
  nonempty class \(U\) lies in \(U\) and in the stable class of \(t_0\)), the representative \(P_0\) (`tangent` and
  `coord_tangent`), and the conjugating point \(b\,c^{-1}\). Then
  \(df(\operatorname{Ad}(bc^{-1})V_1) = \operatorname{Ad}(\varphi(bc^{-1})\varphi(c))Z_0
  = \operatorname{Ad}(\varphi(b))Z_0\).

## Galois stability

Fix \(\sigma\) and take \(q\) from the second conjugation lemma. Since \(\sigma\)
commutes with \(d(D.f)\) (`lieKernelMapLinear_targetMapLinear`) and fixes \(Z_K\),
which comes from \(F\) (`Lie.lieKernelMapLinear_base_fixed`), the shift lemma gives
\(\sigma V_1 = \operatorname{Ad}(D.f(q^{-1}))V_1\). From input 4,
\(Z_0 = \operatorname{Ad}(\varphi(c^{-1}))\,df(V_1)\). Applying \(\sigma\) and using
`adjoint_naturality`, `affineMap_target`, `lieKernelMapLinear_targetMapLinear`, the
formula for \(\sigma V_1\), `lieKernelHomLinear_adjoint` and input 4 again,
\[ \sigma Z_0 = \operatorname{Ad}\bigl(\varphi(\sigma(c^{-1}))\,
   \varphi(D.f(q^{-1}))\,\varphi(c)\bigr) Z_0 \in N\cdot Z_0 . \]

The theorem is elaborated with `set_option maxHeartbeats 1000000`, since the
whole proof is a single declaration.
