# Finite amplitude and the isomorphism test

`middleAmplitude` proves `MiddleAmplitudeStatement`. It takes the middle
cut at zero from `hasMiddleCut` in `MiddleTruncationProof`, and
`exists_topologicalKrullDim_le` gives a natural number $d$ with
$\dim X\le d$. For a bounded constructible complex with ordinary degrees in
$[a,b]$, `middle_bounded` shows that $a$ is a lower middle bound, by
`ge_of_ordinary`, and $b+d$ an upper middle bound, by `le_of_ordinary`
(both in `OrdinaryBoundsProof`). So the middle t-structure is bounded.
Idempotent completeness then follows from `isIdempotentComplete_of_bounded`
in `WeilConjectures.CategoryTheory.Triangulated.TStructure.Karoubian`.

The cohomology tests are proved for a general t-structure $t$ on a
triangulated category, writing the cohomology in degree $i$ as $H^0$ of
the shift by $i$. Let $K$ be bounded above by zero. Then $H^0(K)=0$ if and
only if $K$ is bounded above by $-1$. Indeed $t^{\le 0}K\to K$ is an
isomorphism, so $H^0(K)\simeq t^{\ge 0}K$, and the vanishing of
$t^{\ge 0}K$ characterizes the bound $-1$. Dually, if $K$ is bounded below
by zero, then $H^0(K)=0$ if and only if $K$ is bounded below by $1$. For
this, use the isomorphism $t^{\ge 0}t^{\le 0}\simeq t^{\le 0}t^{\ge 0}$
and the isomorphism $K\to t^{\ge 0}K$. Then $H^0(K)\simeq t^{\le 0}K$,
whose vanishing characterizes the bound $1$. Shifting these tests gives the
induction step. `isLE_iff_vanishing` assumes that $K$ is bounded above.
For each $n$ it proves that $K$ is bounded above by $n$ if and only if
$H^i(K)=0$ for every $i>n$, by induction on the distance from a known upper
bound down to $n$. Dually, `isGE_iff_vanishing` assumes that $K$ is bounded
below and characterizes a lower bound $n$ by $H^i(K)=0$ for every $i<n$.

For `isIso_of_cohomology`, let the t-structure be bounded and complete the
morphism $f$ to a distinguished triangle. Use the homological functor $H^0$
with its tautological shift sequence. Its homological kernel consists of
the objects with $H^i=0$ for all $i$. Since every $H^i(f)$ is an
isomorphism, Mathlib's `mem_homologicalKernel_trW_iff` places $f$ in the
class of morphisms whose cones lie in this kernel. By
`trW_iff_of_distinguished` the cone of the chosen triangle lies there too,
so all its cohomology vanishes. The two tests show
that the cone is bounded above by zero and below by one. Its identity
vanishes by orthogonality, so the cone is zero and $f$ is an isomorphism.
The converse holds because functors preserve isomorphisms.

For the middle t-structure, `perverseCohomology` in `TStructureProof` is
by definition degree-zero truncation after shifting. Its object in degree
$i$ is therefore $H^0$ of the shift by $i$. The predicates `le` and `ge`
are the two halves of the middle t-structure. Mathlib's `le_iff_isLE` and
`ge_iff_isGE` turn them into the bounds used by the two tests.
