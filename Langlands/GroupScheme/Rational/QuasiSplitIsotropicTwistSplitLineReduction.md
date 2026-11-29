# Split-line reduction for isotropic inner twists of quasi-split groups

Let \(L/K\) be a finite Galois extension of fields. Let \(G\) be a
quasi-split reductive group over \(K\), and let \(\xi\) be a cocycle of
\(G\) on \(\operatorname{Spec} L \to \operatorname{Spec} K\).
Suppose that a local identification \(\phi\) of \(G\) with a group \(H\)
has discrepancy \(\xi\) for the conjugation action and that \(H\) contains
a closed cocharacter \(m\colon\mathbb G_m\to H\).
`quasiSplitIsotropicTwistSplitLineReductionOnCover` proves
`QuasiSplitIsotropicTwistSplitLineReductionOnCoverStatement`. It gives
a closed cocharacter \(\nu\colon\mathbb G_m\to G\) over \(K\) and a point
\(g\in G(L)\). On every test with two points of the cover, the value of
the cochain twist \(\xi^g\) belongs to the centralizer of \(\nu\).

The proof transports \(m_L\) across \(\phi^{-1}\) to a cocharacter
\(\chi\) of \(G_L\), identifying its source by `Gm.baseChangeIso`.
On a test scheme over \(L\), its value is the inverse local identification
applied to the value of \(m\) at the same unit. For an automorphism of
\(L/K\), `LocalGroupIso.testPoint_descent` identifies the translated test
point. Naturality of the inverse local identification gives the
translated evaluation. The discrepancy relation then conjugates this
evaluation back to the original one. The conjugating base point
corresponds to the cocycle value on the identity and the translating
automorphism of the cover.

Choose a geometric Borel over \(K\) and a maximal \(K\)-torus in it.
Their base changes give a Borel pair over \(L\).
`borelCocharacterConjugacy` gives a unique cocharacter of this torus
conjugate to \(\chi\) over \(L\) whose dynamic parabolic contains the
Borel. Transport commutes with the torus inclusion and the formation of
dynamic parabolics, and it fixes the base-changed Borel. Thus the
transported representative is again dominant. Transport preserves
inner conjugacy, so the overlap relation shows that the transported
representative is in the class of \(\chi\). Uniqueness makes its
composite into \(G_L\) Galois invariant, and
`GaloisCocharacterDescent.descend` gives \(\nu\) over \(K\).

The base change of \(\nu\) is conjugate to the transported \(m_L\).
The field cover is surjective and fppf, so
`LocalGroupIso.isClosedSubgroup_of_transportedCocharacter_conjugate`
reflects closedness from \(m\). With the conjugacy oriented as
\(\chi=\operatorname{Int}(g)\nu_L\), the overlap identity implies that
\(g(a)^{-1}\xi(a,b)g(b)\) commutes with every value of \(\nu\), including
after pullback to any further test. This is the adjustment proved by
`LocalGroupIso.twist_mem_torusCentralizer_of_conjugate`.

The theorem `isotropicTwistSplitLineReduction` proves
`IsotropicTwistSplitLineReductionStatement` by using the identity
refinement \(M=L\). The proof implements the dominant-cocharacter
argument for the split-line reduction. Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), Proposition 6.22 on
printed p. 378, make the corresponding centralizer reduction via the
maximal-torus argument of Proposition 6.19 for semisimple quasi-split
groups over perfect fields.
[Chapter 6, Galois cohomology](https://www.sciencedirect.com/science/article/pii/S0079816908620711).
