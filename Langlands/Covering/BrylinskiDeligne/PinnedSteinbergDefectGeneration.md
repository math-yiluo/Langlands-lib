# Generation of the Steinberg kernel by long simple defects

The module `Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefectGeneration` works in
the namespace `Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect`, with the
notation of [PinnedSteinbergRootSymbol](PinnedSteinbergRootSymbol.md). Its main results
assume that \(\pi\) = `pinnedSteinbergProjection p M r` is a universal central extension,
and they use a unit \(v\) with \(v^2\ne1\).

## Definitions

- `DefectsIn p r K α`: every torus defect \(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) at
  the root \(\alpha\) lies in the subgroup \(K\) of the Steinberg group.
- `IsLongRoot p α`: \(|\langle\beta,\alpha^\vee\rangle|\le|\langle\alpha,\beta^\vee\rangle|\)
  for every root \(\beta\), with `p.rootDatum.pairing a b` read as
  \(\langle\alpha,\beta^\vee\rangle\). This is the comparison that defines the long simple
  roots in `PinnedHigherRankMatsumotoKernelStatement`.

## Transport of defect membership

- `defectsIn_of_conjugation`: let \(g\) in the Steinberg group carry, modulo \(\ker\pi\),
  the coroot points and the two root lines of \(\alpha\) to those of \(\beta\), scaling the
  root lines by \(c\) and \(c^{-1}\). Then membership of the defects at \(\beta\) in \(K\)
  implies membership of the defects at \(\alpha\). The proof is
  `defect_eq_of_conjugation` of `PinnedSteinbergDefectComparison`, which expresses
  \(d_\alpha(a,b)\) as \(d_\beta(a,c)^{-1}d_\beta(b,c)^{-1}d_\beta(a,b)d_\beta(ab,c)\).
- `defectsIn_of_model_conjugation`: the same, from a conjugation by a rational point
  \(n\) of the model. The point is lifted to the Steinberg group by surjectivity of
  \(\pi\).
- `defectsIn_opposite`: membership passes from \(\alpha\) to \(-\alpha\), with \(n\) the
  image of the Weyl matrix under `M.rootRankOne α` and \(c=-1\).
- `exists_simple_defectsIn_of_isPos`: for a positive root \(\alpha\),
  `ChevGroup.exists_rootRankOne_eq_conj_simple` gives a simple root \(i\), a Weyl group
  element \(w\) with \(w(i)=\alpha\), and a rational point conjugating the rank-one
  homomorphism of \(\alpha\) to that of \(i\). Membership passes from \(i\) to \(\alpha\).
  Since \(w\) preserves the pairing, \(i\) is long when \(\alpha\) is.
- `defectsIn_of_unit_pairing`: if \(\langle\alpha,\beta^\vee\rangle=\pm1\), membership
  passes from \(\beta\) to \(\alpha\). By `commutator_torusWord_torusWord`,
  \[
    d_\alpha\bigl(a,c^{\langle\alpha,\beta^\vee\rangle}\bigr)
      = [h_\beta(c),h_\alpha(a)]^{-1}=[h_\alpha(a),h_\beta(c)]
      = d_\beta\bigl(c,a^{\langle\beta,\alpha^\vee\rangle}\bigr)^{-1},
  \]
  and \(c\mapsto c^{\pm1}\) is a bijection of \(k^\times\). This is Matsumoto's
  Lemma 5.4 (c).

## From long simple roots to all roots

- `defectsIn_of_long`: if the defects at every long root lie in \(K\), so do the defects
  at every root. Take a root of maximal length (for `RootPairing.posRootForm ℤ`) among
  those whose defects are not in \(K\). It is not long, so some root \(\beta\) has
  \(|\langle\beta,\alpha^\vee\rangle|>|\langle\alpha,\beta^\vee\rangle|\). The table of
  pairs of pairings of a reduced crystallographic root pairing then gives
  \(\langle\alpha,\beta^\vee\rangle=\pm1\) and \(\beta\) strictly longer than
  \(\alpha\). So the defects at \(\beta\) lie in \(K\), and by
  `defectsIn_of_unit_pairing` so do those at \(\alpha\).
- `defectsIn_of_long_simple`: if the defects at every long simple root lie in \(K\), so
  do the defects at every root. A long positive root is conjugate to a long simple root
  (`exists_simple_defectsIn_of_isPos`). A long negative root is the opposite of a long
  positive root (`defectsIn_opposite`).
- `exists_isLongRoot_simple`: a root of maximal length is long. If it is negative,
  replace it by its opposite. It is conjugate to a simple root, which is then long.
- `ker_le_of_long_simple`: assume that the projection from the torus-defect quotient,
  `pinnedTorusDefectProjection p M r`, is injective. Then every subgroup \(K\le\ker\pi\)
  containing the defects at the long simple roots contains \(\ker\pi\). Indeed \(\pi\)
  factors through the torus-defect quotient (`pinnedTorusDefectProjection_comp`), so
  \(\ker\pi\) is the kernel of `SteinbergGroup.toTorusDefectQuotient`. That kernel is the
  normal closure of all torus defects (`SteinbergGroup.ker_toTorusDefectQuotient`). The
  subgroup \(K\) is normal because it is central, and it contains all torus defects by
  `defectsIn_of_long_simple`.

These are Matsumoto's reductions of all root cocycles to the cocycle at a long simple
root (Lemma 5.4 and Lemma 5.8), carried out for the torus defects themselves. Matsumoto
uses them in Corollary 5.11 to identify the kernel of the Steinberg extension.

## Sources

- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Ann. Sci. École Norm. Sup. (4) 2 (1969), registered as
  `matsumoto-1969-sous-groupes-arithmetiques` (SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`): Lemma 5.4 on
  printed pp. 25–26, Lemma 5.8 on printed pp. 29–30, Corollary 5.11 on printed
  pp. 30–31.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups`: Chapter 6, the proof of Theorem 8 (b)
  (printed pp. 43–45), where the kernel of the torus-defect quotient is generated by the
  torus defects.
