# The relative geometric cycle for the two central quotients

`GeometricCycleStatement` takes two geometric lifts over a field of characteristic zero with a common inner section and automorphism. There is a unique representative prescribed by the lifts and a unique differential inducing $(1-\theta)\pi$ on representatives. The prescribed pair is a cycle in this quotient complex. Changing either conjugator while preserving the underlying twisted elements and their respective torus coordinates modulo $1-\theta$ changes the pair by a total boundary.

Write $v,w$ for the cochains whose images in the simply connected cover are $g u(\sigma)\sigma(g)^{-1}$ for the two choices of $g$. The first coordinate in `GeometricLift.Represents` projects `GeometricLift.paired`, namely $(v^{-1},w)$, to the quotient $U$ of the two preimage tori. The second projects $(t,t'^{-1})$ to the quotient $S$ of the two maximal tori. Both quotients use the anti-diagonal central relation. Uniqueness refers to the prescribed representative with both lifts fixed. The change of lifts uses the boundary of `Principal.TorusComplex` with degree-zero argument in $U$.

This is the geometric construction for $H_1=H$ in KS §4.4 on geometric points. The hypotheses are the pointwise descent, regularity and norm conditions of `GeometricLift`. The statement does not identify admissible embeddings from a matching pair or construct the dual cycle.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–39 for the two quotients, Lemma 4.4.A and the geometric representative of the relative invariant.
