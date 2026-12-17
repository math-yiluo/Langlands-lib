# The stabilizer action on a quotient object

`SectionTorsorActionStatement` isolates the action on a torsor used in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2, p. 31, in the
construction preceding Proposition 2.2.1. It applies to the entire action
space, including points outside the orbit of the section.

Let \(H\) be the stabilizer over the section. Suppose a homomorphism
\(\chi^*H\to I\) to the universal stabilizer is equivariant for
conjugation. On a test scheme with parameter \(c\), take a left
\(G\)-torsor \(P\) with equivariant map \(\phi\) to the action space
whose invariant is \(c\). Here `IsOrbitObject` uses the identity inclusion.
Then \(c^*H\) acts on \(P\). For every point \(t\) of \(P\), apply the
homomorphism at \(\phi(t)\), then act on \(t\) by the resulting element
of \(G\). `sectionOperator` implements this evaluation on each test
after base change. The formula determines the action uniquely. It commutes
with the given left action of \(G\) and preserves \(\phi\).
