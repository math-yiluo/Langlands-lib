# Root geometry for the universality of the Steinberg presentation

The module `Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergRootGeometry`
belongs to the namespace `Langlands.Covering.BrylinskiDeligne.HigherRankSteinberg`.
It collects the facts about roots used in the proof of
`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement`
(see [PinnedHigherRankSteinbergUniversalProof](PinnedHigherRankSteinbergUniversalProof.md)).
Throughout, `P : RootDatum J X Y` is a root datum and \(\langle i,j^\vee\rangle\)
is `P.pairing i j`. The opposite root of \(i\) is `negIndex P i`, written \(-i\).

## Pairings

- `pairing_opp_right`, `pairing_opp_left`: pairings change sign under
  \(i\mapsto -i\) in either variable.
- `pairing_reflect_reflect`: the reflection `P.reflectionPerm i` preserves
  pairings. `pairing_reflectionPerm_left` computes
  \(\langle s_i j,l^\vee\rangle=\langle j,l^\vee\rangle-\langle j,i^\vee\rangle\langle i,l^\vee\rangle\).
- `pairing_of_root_eq`: a pairing computed from an expression of the root.
- `reflectionPerm_ne_self`: if \(\langle i,\gamma^\vee\rangle\ne0\) then
  \(s_\gamma i\ne i\). `reflectionPerm_ne_axis`: \(s_\gamma\) maps a root
  different from \(\pm\gamma\) to a root different from \(\pm\gamma\).
- `reflectionPerm_reflectionPerm'`: \(s_{s_i j}=s_i s_j s_i\).

For a reduced root datum with finitely many roots:

- `pairing_pair_mem` lists the possible pairs
  \((\langle i,j^\vee\rangle,\langle j,i^\vee\rangle)\), and
  `pairing_pair_mem_of_ne` lists them for \(j\ne\pm i\). Both come from
  Mathlib's classification for crystallographic reduced root pairings
  (`pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed` and its primed form),
  through `pairingIn_eq_pairing`.
- `pairing_bound`: every pairing lies in \([-3,3]\).
  `pairing_mul_le_three`: for \(j\ne\pm i\),
  \(0\le\langle i,j^\vee\rangle\langle j,i^\vee\rangle\le 3\), and one pairing
  vanishes exactly when the other does.
- `reflectionPerm_ne_opp_self` and `reflectionPerm_ne_pair`: if
  \(\gamma\ne\pm i\), then \(s_\gamma i\ne -i\). If moreover
  \(\langle i,\gamma^\vee\rangle\ne0\), then \(s_\gamma\) moves both \(i\)
  and \(-i\) off the pair \(\{i,-i\}\).

## Heights

- `axisHeight i j` is the integral height
  \(z\mapsto 2\langle z,j^\vee\rangle-\langle i,j^\vee\rangle\langle z,i^\vee\rangle\).
  It has the same defining expression as the separating height of
  [HigherRankSteinbergWeyl](HigherRankSteinbergWeyl.md), so its evaluation
  formula `axisHeight_apply` is proved by that module's
  `separatingHeight_apply`. It vanishes on \(i\) (`axisHeight_root_left`) and is positive on \(j\) when
  \(j\ne\pm i\) (`axisHeight_pos`, from `pairing_mul_le_three`).
- `height_reflect`: a height vanishing on \(i\) is invariant under \(s_i\).
- `exists_height_zero_pos`: for \(j\ne\pm i\) some height vanishes on \(i\)
  and is positive on \(j\).
- `exists_height_pos_pos`: for \(j\ne -i\) some height is positive on both
  \(i\) and \(j\). If \(j=i\), take \(\langle\cdot,i^\vee\rangle\). Otherwise
  take \(4\theta+\langle\cdot,i^\vee\rangle\) with \(\theta\) from
  `exists_height_zero_pos`; the bound \(|\langle j,i^\vee\rangle|\le3\) keeps
  it positive on \(j\).

## Neighbors

Here `b` is a base of `P`, and `wordPerm l` is the product of the simple
reflections in a list `l` of simple roots (module
[HigherRankSteinbergTorus](HigherRankSteinbergTorus.md)).

- `simple_ne_opp_simple'`: a simple root is not the opposite of a simple
  root.
- `pairing_wordPerm`: `wordPerm l` preserves pairings, and `wordPerm_conj`
  conjugates \(s_i\) to \(s_{w i}\).
- `exists_simple_neighbor`: if the Cartan matrix `b.cartanMatrix` is
  indecomposable and there are at least two simple roots, every simple root
  has a different simple root with nonzero pairing. Otherwise the Cartan
  matrix would be block triangular for the partition separating that simple
  root from the others, contradicting
  `Matrix.isIndecomposable_iff_blockTriangular_const`.
- `exists_neighbor_root`: under the same hypotheses every root \(\alpha\) has a
  root \(\gamma\ne\pm\alpha\) with \(\langle\alpha,\gamma^\vee\rangle\ne0\).
  Write \(\alpha\) as a Weyl translate of a simple root
  (`exists_wordPerm_simple`) and transport a simple neighbor.
- `exists_b2_partner`: if \(\langle\alpha,\gamma^\vee\rangle\ne\pm1\) for
  every root \(\gamma\), some root \(a\) satisfies
  \(\langle\alpha,a^\vee\rangle=2\) and \(\langle a,\alpha^\vee\rangle=1\).
  So \(\alpha\) is the long root \(2a+c\) of a system of type \(B_2\). Take
  a neighbor \(\gamma\) of \(\alpha\) and go through the possible pairs of
  pairings. The pairs with \(\langle\alpha,\gamma^\vee\rangle=\pm1\) are
  excluded. The pairs \((2,1)\) and \((-2,-1)\) give \(a=\gamma\) and
  \(a=-\gamma\). For the pairs \((3,1)\) and \((-3,-1)\) the reflected root
  satisfies \(\langle\alpha,(s_\gamma\alpha)^\vee\rangle=2-3=-1\), which is
  excluded.

## Weyl words of arbitrary roots

`weyl_conjugatesRoots`: let `D : ChevalleyLieData P b` be Chevalley data,
`M` a Chevalley model over a field \(k\), with indecomposable Cartan matrix,
at least two simple roots and a finite free character lattice. In the
torus-defect quotient `ChevQuotient D k`, the Weyl word \(w_\gamma(a)\) of any
root conjugates each root line \(x_j\) onto the line of \(s_\gamma j\), with a
unit scale (`ConjugatesRoots`). Write \(\gamma=w\,i\) with \(i\) simple. Then
\(w_\gamma(a)\) is a torus correction of the conjugate of \(w_i(1)\) by the
lifted word of \(w\) (`liftWord_conj_w`). Conjugation by torus words, simple
Weyl words and lifted words permutes the root lines
(`torusWord_conjugatesRoots`, `simpleWeyl_conjugatesRoots`,
`liftWord_conjugatesRoots`), and `wordPerm_conj` identifies the resulting
permutation with \(s_\gamma\).

## Relation to the source

Steinberg's proof of Theorem 10 (Lectures, Chapter 7, printed pp. 49–51) uses
these facts implicitly. Step (6a) uses the bound
\(\langle\alpha,\beta^\vee\rangle\langle\beta,\alpha^\vee\rangle\le3\) for
\(\alpha\ne\pm\beta\). Step (6b) uses the existence of a root \(\gamma\) with
\(\langle\alpha,\gamma^\vee\rangle=1\) unless the system has type \(C_n\) and
\(\alpha\) is long, where \(\alpha=\beta+2\gamma\). The statement
`exists_b2_partner` is the form of that dichotomy used here.

## Sources

- Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups`; PDF page = printed page plus 13.
  Chapter 7, proof of Theorem 10, steps (6a) and (6b), printed p. 50 (PDF
  p. 63).
