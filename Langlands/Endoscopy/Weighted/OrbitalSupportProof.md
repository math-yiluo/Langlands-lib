# Support of local orbital duals on fibers of the class map

`Langlands.Endoscopy.Weighted.OrbitalGerm.orbitalSupport` proves
[`OrbitalSupportStatement`](OrbitalSupport.md). The support assertions
`OrbitalSpace.fiberSupport` and `OrbitalSpace.finiteOrbitSupport` use only the
data of an `OrbitalSpace`. The dimension bound
`OrbitalSpace.fiberDimension` takes `FiniteOrbitCharacterTestsStatement` as a
hypothesis; `orbitalSupport_of_tests` assembles the three parts from that
hypothesis, and `orbitalSupport` supplies it by
`Langlands.HarmonicAnalysis.Distribution.finiteOrbitCharacterTests`, the second
half of `TwistedOrbitTestsStatement`, proved in
`Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTestsProof`.

Throughout, $T$ is the presentation `P.test` of $A.Q$ by tests on $X$,
$\pi$ is the class map and $W_c$ is `vanishing A (classFilter p c)`, the
elements of $A.Q$ whose regular evaluations vanish for all indices $i$ with
$p(i)$ near $c$. The local dual at $c$ is the annihilator of $W_c$.

## Vanishing near a class

`OrbitalSpace.test_mem_vanishing`: if a test $f$ vanishes on $\pi^{-1}(c)$,
then $T f\in W_c$. The support of $f$ is compact, so its image under the
continuous map $\pi$ is compact, hence closed in the Hausdorff space $Y$. It
does not contain $c$. For $p(i)$ in the open complement, $f$ vanishes on
$\pi^{-1}(p(i))$, and the field `fiber` of the presentation gives
$A.\mathrm{eval}_i(Tf)=0$.

## Lifting elements vanishing near finitely many classes

`OrbitalSpace.exists_test_of_mem_iInf`: let $S\subseteq Y$ be finite and
$q\in\bigcap_{c\in S}W_c$. Write $q=Tf$ by surjectivity. For each $c\in S$
choose a clopen $V_c\ni c$ such that $A.\mathrm{eval}_i(q)=0$ whenever
$p(i)\in V_c$; clopen sets form a basis of the locally compact totally
disconnected Hausdorff space $Y$ (`isTopologicalBasis_isClopen`). The finite
union $V$ of the $V_c$ is clopen, so $\pi^{-1}(V)$ is clopen in $X$ and
$g=f\cdot\mathbf 1_{\pi^{-1}(V)}$ is a test
(`Whittaker.BruhatCompatibleSupport.clopenCutoff`). Every regular evaluation of
$Tg$ is zero:

* if $p(i)\in V_c$ for some $c\in S$, then $g$ and $f$ agree on
  $\pi^{-1}(p(i))$, so `fiber` applied to $g-f$ gives
  $A.\mathrm{eval}_i(Tg)=A.\mathrm{eval}_i(q)=0$;
* if $p(i)\notin V$, then $g$ vanishes on $\pi^{-1}(p(i))$ and `fiber` gives
  zero directly.

The evaluations separate $A.Q$ (`orbitalQuotient`), so $Tg=0$. Hence $f-g$
vanishes on $\pi^{-1}(S)$ and $T(f-g)=q$.

## The finite support statement

`iSup_geometricAt` rewrites the sum of local duals over the
finite set $S$ as the annihilator of $\bigcap_{c\in S}W_c$, by
`Subspace.dualAnnihilator_iInf_eq` (for a finite family of subspaces of a
vector space the annihilator of the intersection is the sum of the
annihilators). `OrbitalSpace.fiberSupport` then reads: $\tau$ kills
$\bigcap_{c\in S}W_c$ if and only if $\tau\circ T$ kills every test
vanishing on $\pi^{-1}(S)$. The forward direction applies
`test_mem_vanishing` at each $c\in S$. The converse lifts an element of the
intersection with `exists_test_of_mem_iInf`.

## The dimension bound

`OrbitalSpace.fiberDimension` assumes `FiniteOrbitCharacterTestsStatement`
(universes of $G$ and $X$ equal). The fiber $Z=\pi^{-1}(c)$ is closed, invariant
because $\pi$ is invariant, and has finitely many orbits by the field
`finite`. The hypothesis supplies a finset $s$ of tests with at most as many
elements as orbits in $Z$, detecting the distributions supported on $Z$ that
transform by $\omega$.

Let $v(f)$ be the image of $Tf$ in `LocalTests A (classFilter p c)`. The
images $v(f)$, $f\in s$, span the local quotient. By
`Submodule.dualAnnihilator_eq_bot_iff` it suffices that a linear form $l$ on
the quotient vanishing on all $v(f)$ is zero. Put $D=l\circ\mathrm{mk}\circ T$.
It is supported on $Z$ by `test_mem_vanishing`. It transforms by $\omega$
by the field `transforms`. It vanishes on $s$. Hence $D=0$, and $l=0$ because
$T$ and the quotient map are surjective. The quotient is therefore finitely
generated, and `finrank_span_finset_le_card` with `Finset.card_image_le`
bounds its dimension by the cardinality of $s$, hence by the number of
orbits.

## Finite unions of orbits

`OrbitalSpace.finiteOrbitSupport`. By `Submodule.mem_iSup_iff_exists_finset` an
element of `geometric A (classFilter p)` lies in the sum of the local duals
over a finite set $S$ of classes. Choose one representative (`Quotient.out`)
of every orbit in each fiber over $S$, a finite set by the field `finite`.
Every point of $\pi^{-1}(S)$ lies in the orbit of its representative, so
`fiberSupport` and `supportedOn_mono` give support on the finite union of
these orbits. Conversely, if $\tau\circ T$ is supported on the orbits of a
finite set $s$ of points, invariance of $\pi$ puts these orbits inside
$\pi^{-1}(\pi(s))$. Then `fiberSupport` for the finite set $\pi(s)$ places
$\tau$ in the sum of the local duals over $\pi(s)$, which lies in
`geometric A (classFilter p)`.

The cutoff argument corresponds to C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.5.1(1)
pp. 119–120, I.5.4(1) pp. 129–130 and II.2.1 pp. 259–260
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`), as
described on the page of the statement.
