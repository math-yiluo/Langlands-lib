# Regularity and invertibility in the upper row: proof

`Langlands.Endoscopy.TwistedGL.topBijection` proves `TopBijectionStatement`,
the analytic part of AGIKMS, Lemma 3.4.1(3), p. 70, in the model of
normalized induction on an ordered block decomposition. The source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Notation

Let \(B\) be a block shape with blocks \(\pi_1,\dots,\pi_m\) and exponents
\(s\in\mathbb C^m\), and write \(i^{\rm rev}\) for the reversed index. The
twisted data live on the reversed shape: the block \(\delta_i\) of
`thetaBlocks` is \(\pi_{i^{\rm rev}}\) pulled back along the continuous
pinned twist `glTwistContinuous` of the general linear group of that block,
and `thetaParameter` gives \(t_i=-s_{i^{\rm rev}}\). The permutation
\(\rho\) acts on the indices of the reversed shape. As in
`permutationInversions`, an inversion of a permutation \(w\) is a pair
\((a,b)\) with \(a<b\) and \(w(b)<w(a)\). Throughout, \(N(w,\cdot,\cdot)\)
is the normalized operator for the fixed character \(\psi\) and its
self-dual Haar measure \(\nu\).

## Proof

**Transport of the hypotheses.** The representation of \(\delta_i\) is the
representation of \(\pi_{i^{\rm rev}}\) composed with the continuous group
automorphism \(e\) = `glTwistContinuous c (B.size i.rev) hc hcont`. Hence
\(\delta_i\) is irreducible by `isIrreducible_comp_continuousMulEquiv_iff`,
admissible by `isAdmissible_comp_continuousMulEquiv` and tempered by
`PadicField.TopologicalData.isTempered_comp_continuousMulEquiv`. This is the
first conjunct of the statement.

**Zero gaps.** If \(i<j\) and \(\rho(j)<\rho(i)\), the hypothesis gives
\(\operatorname{Re}s_{i^{\rm rev}}=\operatorname{Re}s_{j^{\rm rev}}\), hence
\[
  \operatorname{Re}(t_i-t_j)
  =\operatorname{Re}s_{j^{\rm rev}}-\operatorname{Re}s_{i^{\rm rev}}=0 .
\]
The exponents themselves need not vanish or coincide.

**Holomorphy for \(\rho\).** Every inversion of \(\rho\) has real gap
\(0\ge 0\), so `temperedHolomorphy` (Mœglin–Waldspurger §I.1 (2) on the
closed positive chamber) shows that \(N(\rho,\delta,\cdot)\) is holomorphic
at \(t\). This is the second conjunct.

**Holomorphy for the inverse.** The blocks of \(\rho\delta\) are
\(\delta_{\rho^{-1}(k)}\), again irreducible, admissible and tempered, and
\((\rho t)_k=t_{\rho^{-1}(k)}\). Let \((x,y)\) be an inversion of
\(\rho^{-1}\), and put \(i=\rho^{-1}(y)\), \(j=\rho^{-1}(x)\). Then \(i<j\)
and \(\rho(j)=x<y=\rho(i)\), so
\(\operatorname{Re}((\rho t)_x-(\rho t)_y)=-\operatorname{Re}(t_i-t_j)=0\).
By `temperedHolomorphy`, \(N(\rho^{-1},\rho\delta,\cdot)\) is holomorphic at
\(\rho t\).

**Holomorphy on the twice permuted data.** The blocks of
\(\rho^{-1}\rho\delta\) are \(\delta_{\rho^{-1}((\rho^{-1})^{-1}(k))}\) and
the exponents are \(t_{\rho^{-1}((\rho^{-1})^{-1}(k))}\); both indices
reduce to \(k\). Every inversion of \(\rho\) therefore again has real gap
zero, and `temperedHolomorphy` shows that \(N(\rho,\rho^{-1}\rho\delta,\cdot)\)
is holomorphic at \(\rho^{-1}\rho t\). The Lean proof keeps these data in
the form \(\rho^{-1}\rho\delta\), \(\rho^{-1}\rho t\) required by the next
step rather than rewriting them to \(\delta\), \(t\).

**Bijectivity of the values.** Let \(R\) be a value of
\(N(\rho,\delta,\cdot)\) at \(t\).
`normalizedValue_bijective_of_inverse_holomorphic`, applied with
`normalizedCocycle` and the two holomorphy results above, shows that \(R\)
is bijective: by the cocycle relation the composites of consecutive values
for \(\rho\), \(\rho^{-1}\), \(\rho\) are values of the identity operator,
hence bijective. This needs only irreducible admissible blocks.

**The composite.** For a pinned pullback \(P\) and a representation
equivalence \(E\), the map \(f\mapsto E(R(P(f)))\) is the composite of the
linear equivalence underlying `P.equiv`, the bijection \(R\) and the linear
equivalence underlying \(E\), hence bijective.

## Relation to the source

AGIKMS prove Lemma 3.4.1(3) by noting that the intertwining operator
between two standard modules with isomorphic Langlands quotients is
nonzero, so that its composite with the final isomorphism is a nonzero
element of a Hom space which is one-dimensional by their Lemma 3.1.1. The
proof here uses no dimension count. It applies tempered holomorphy in both
directions, which is possible because the inversion condition makes every
relevant real gap zero, and concludes with the normalized cocycle relation.
Neither the existence of a particular final equivalence nor its Whittaker
normalization enters; the last assertion holds for every equivalence.
