# Twisted transport of Jacquet coefficients

## The quotient map

Let \(G\) be a nonarchimedean group, \(A\) a smooth complex representation,
\(\theta\) a continuous group automorphism with continuous inverse, and \(T\)
a complex linear equivalence of its space satisfying
\(T\pi(g)v=\pi(\theta g)Tv\). Write \(U'=\theta U\), expressed by
`hU : ∀ g : G, g ∈ U ↔ θ g ∈ U'`. The map
`Langlands.Aubert.Twisted.jacquetMap θ A T hT hU` is the linear equivalence
\[
 q_U:A_U\longrightarrow A_{U'},\qquad [v]_U\longmapsto[Tv]_{U'}.
\]
It specializes `Jacquet.Localization.transportEquiv` to the trivial
characters and the restriction `General.GroupTransport.subgroupEquiv θ hU`.
Indeed \(T\) carries \(\pi(u)v-v\) to \(\pi(\theta u)Tv-Tv\), and the inverse
transports the relations back. The group and coefficient universes are independent.

## The statement

`JacquetTransportStatement` assumes local compactness for Haar normalization.
It states the formula on representatives and the following laws.

* For closed \(U,U'\), with \(M,M'=\theta M\) normalizing their respective
  radicals, let \(m'=\theta m\). The Haar moduli of conjugation satisfy
  \(\delta_U(m)=\delta_{U'}(m')\), and so do their inverse half-characters.
  With \(r_U\) the action in `General.normalizedJacquetFunctor`,
  \(q_U(r_U(m)x)=r_{U'}(m')q_U(x)\) on all classes. The characters are the
  actual `HaarModulus.closedRestrictCharacter` and
  `HaarModulus.closedInverseHalfCharacter`. Their equalities are conclusions.
  `General.GroupTransport.closedRestrictCharacter_transport` and
  `closedInverseHalfCharacter_transport` give these comparisons, and
  `General.normalizedJacquetFunctor_obj_apply` gives the action
  \(r_U(m)[v]=\delta_U(m)^{-1/2}[\pi(m)v]\).
* Given \(U\le N\), \(N'=\theta N\) and the transported inclusion
  \(U'\le N'\), the two `Jacquet.Localization.transitionLinear` maps commute
  with \(q_U,q_N\). This is the coefficient part of the projection square.
* When \(\theta^2=1\) and \(T^2=1\), `reverseMembership` identifies the
  return subgroup under the same automorphism. The target says
  \(q_{U'}q_U x=x\). Only this clause needs the two involution hypotheses.

The statement is a target. Its scope isolates the formulas from the finite
length, block and reductive hypotheses of the source. In the source, restrict
an extended representation to \(G\) and take \(T=\widetilde\pi(\theta)\).

## Position in the connected complex

Use `General.StandardComplex.removedFamily` to index the subgroups by
\(s=S\setminus J\), so \(U(s)=N_{P_J}\) and \(U(as)=N_{P_{aJ}}\) for the
induced permutation \(a\). With the semidirect decompositions and closed
radicals of `General.Complex.Term`, the Levi action above is exactly the
one inflated to \(P(s)\) and twisted by \(\delta_{P(s)}^{1/2}\) in
`General.Complex.coefficientRepresentation`. For this complex the coefficient
universe specializes to `max uG uV`. Its `transition_eval` uses precisely
the nested quotient transition above, under the connected diagram's
unimodularity and monotonicity hypotheses.

In the decreasing wedge coordinates of `Langlands.Aubert.Twisted.orientationMap`,
the tensor product on a coordinate \(f\) has value at \(g\) given by

```lean
orientationMap a s 1 • jacquetMap θ A T hT hU
  (Induction.eval (P s) (General.Complex.coefficientRepresentation P M U h hc A s) f (θ g))
```

Here `h` supplies the decompositions, `hc` the closedness proofs, and `hU`
relates `U s` to `U (s.map a.toEmbedding)`. The expression is a value in
the target Jacquet module. The argument \(\theta g\) equals
\(\theta^{-1}g\) for the involution. Constructing transport of smooth induced
functions and proving compatibility of the full differential are separate
from these coefficient laws.

## Sources

* `agikms-2410-13504-v3`, Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
  `Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
  folder SHA-256 `f6f6af43b252725eb21cf10016a5b2017d52f439438f66f0df99aebc883c2042`,
  PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  Appendix B.1 pp. 156–157 (normalized actions, projections, tensor product),
  B.4 pp. 161–162 (involution and the formula for \(X_J(\theta)\)).
* `cheng-kaletha-2607-10660-v1`, Cheng and Kaletha,
  `Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
  folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
  PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
  §2.7 pp. 14–15, (2.7.1), the explicit formula following it and Lemma 2.7.1(1).
