# Proof of the finite restriction criterion

`Langlands.Endoscopy.Tempered.howeGerm` proves `HoweGermStatement`: under
Howe finiteness, the invariant fiber conditions and a bounded Fourier germ
for every character, each character has one neighborhood of zero on which
the local expansion holds for **all** chart tests.

## Declarations

The file proves two theorems about the expansion and eight public lemmas in
the namespace `Langlands.Endoscopy.Tempered.HoweGerm`, one for each step of
the proof. None of the lemmas refers to a character family.

* `howeGermOfFiniteRange` has the conclusion of `HoweGermStatement` under
  a weaker finiteness hypothesis. It does not assume `HoweFinite G L`. For
  each character \(i\) it asks for a distribution \(Q\) with orbital support
  on a compact set that represents \(\Theta_i\) near the identity in the
  sense of `BoundedFourierGerm`. It also asks that the restrictions to
  \(L\)-invariant tests of the dilates `dilateDistribution (t n ^ 2) Q`
  lie in one finite-dimensional space of linear forms.
* `howeGerm` derives these hypotheses from `HoweFinite G L` by `bounded`
  and applies `howeGermOfFiniteRange`.
* `simultaneous`: if a sequence lies in a finite-dimensional space \(W\) of
  linear forms on \(V\), and vanishes eventually at each vector satisfying a
  predicate \(P\), then eventually it vanishes at all such vectors at once.
* `vanishes`: let the distributions \(R_n\) be invariant and suppose that
  they eventually kill every test vanishing on the finite cone \(N\) of the
  germ. Then they eventually kill every test killed by all the regular and
  lower orbital distributions of the germ.
* `extractCoefficients`: suppose a sequence in a finite-dimensional space
  of linear forms eventually kills each vector of the common kernel of
  finitely many forms \(A_o\), \(C_j\). Then some member of the sequence is
  \(\sum_o a_oA_o+\sum_j b_jC_j\).
* `uniform` combines the two previous lemmas. On a space \(V\) of tests on
  which all the \(R_n\) lie in one finite-dimensional \(W\), some \(R_n\) is
  a linear combination of the regular and lower orbital distributions.
* `dilate_support`: when the group action commutes with field scalars, the
  dilate of an orbitally supported distribution by \(t\) has orbital support
  on every set containing \(tK\).
* `offFiber`: let \(\chi\) be continuous and invariant and let the scalars
  \(t_n\) tend to zero. Then the dilates by \(t_n\) of a distribution with
  orbital support on a compact \(K\) eventually kill each test that vanishes
  on \(\chi^{-1}(\chi(0))\).
* `onLattice`: if \(\varphi\) is supported in \(aU\), the dilate by \(a\) of
  its Fourier transform \(T\varphi\) is invariant by translations in the
  annihilator \(L\) of \(U\).
* `bounded`: Howe finiteness for \(L\) puts the restrictions to
  \(L\)-invariant tests of all the dilates of \(Q\) by scalars \(t_n\to0\)
  in one finite-dimensional space of linear forms.

## The proof

Fix one character and write its local Fourier germ as \(Q(T\varphi)\).
Put \(s_n=t_n^2\), and let \(R_n\) be the pushforward of \(Q\) by scalar
multiplication by \(s_n\), that is, \(R_n(f)=Q(x\mapsto f(s_nx))\).

1. In `dilate_support` the scalar action commutes with the group action.
   Thus \(R_n\) is invariant and its support is controlled by the orbits
   through \(s_n K\). These sets are all contained in the compact image of
   \((\{0\}\cup\{s_n:n\in\mathbb N\})\times K\) under scalar multiplication.
   By `bounded`, Howe finiteness puts all the restrictions to the space
   \(V\) of \(L\)-invariant tests in one finite-dimensional subspace \(W\)
   of \(V^*\). In `howeGermOfFiniteRange` this finite-dimensional bound is
   a hypothesis on the sequence of each individual character, and the proof
   of `howeGerm` obtains it from Howe finiteness by `bounded`.
2. If a test vanishes on the fiber \(\chi^{-1}(\chi(0))\), the image under
   \(\chi\) of its compact support misses \(\chi(0)\). The tube lemma
   applied over \(\{0\}\times K\) shows that eventually \(\chi(s_n K)\)
   avoids this image. Invariance of \(\chi\) gives eventual vanishing of
   \(R_n\) on the test. This is `offFiber`.
3. Let \(E\) be the space of tests killed eventually by the \(R_n\).
   Every element of its algebraic annihilator is invariant and, by step 2,
   supported on the fiber, which is the finite cone of the germ given by
   `CharacterGerm.InvariantFiber`. `finiteOrbitDistributionSpanning` places
   each such element in the span of the orbital distributions attached to
   the orbits of the cone. The double annihilator identity now implies that
   a test killed by all the regular and lower orbital distributions belongs
   to \(E\). This proves `vanishes`.
4. On the common kernel in \(V\), choose finitely many evaluations that
   span the corresponding evaluations on \(W\). Eventual vanishing on
   these finitely many tests is simultaneous (`simultaneous`). Consequently
   for some \(n\) the restriction of \(R_n\) to \(V\) kills the entire
   common kernel. `extractCoefficients` uses the finite intersection of
   kernels to express this restriction as a linear combination of the
   restricted orbital distributions, with separate sums for regular and
   lower terms; `uniform` records the result for the \(R_n\).
5. Intersect the chart neighborhood with \(s_n U\). For \(\varphi\)
   supported there, the function \(x\mapsto T\varphi(s_n^{-1}x)\) lies
   in \(V\) by symmetry, bilinearity and the annihilator condition
   (`onLattice`). Evaluating the expansion on this test cancels the
   dilation on \(Q\). Each orbital term of dimension \(d\) acquires
   `dilationRadius (t n) ^ d` by square homogeneity. Absorb these factors
   in the coefficients, then choose the coefficients and neighborhoods
   for all characters.

The coefficients and the neighborhood depend on the character, and no
uniqueness of the coefficients is claimed, in agreement with
`HoweGermStatement`.
