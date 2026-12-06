# Reduction of the parahoric subgroup of \((s)^e\) to its diagonal blocks

Let \(F\) be a field with a valuation, with ring of integers \(\mathfrak o\),
residue field \(k\) and uniformizer \(\varpi\), and let \(m + 1 = es\) with
\(s > 0\).

* `wholeShape s hs` is the block shape of \(s\) with a single block.
* `blockRepeat hs hN` is the shape \((s)^e\): `repeatShape` of the
  one-block shape, that is, \(e\) consecutive blocks of size \(s\).
* `blockCoord hN j a` is the coordinate \(js + a\), position \(a\) of block
  \(j\) (counted from zero).
* For a block shape \(\gamma\) of \(m + 1\), \(I_\gamma\) is
  `J0 F (blkOf γ)`, the preimage in \(GL_{m+1}(\mathfrak o)\) of the
  standard parabolic subgroup \(P_\gamma(k)\).
* `blockLeviReduction hs hN : I_{(s)^e} →* (Fin e → GL_s(k))` reduces
  modulo the maximal ideal and keeps the \(e\) diagonal blocks of size
  \(s\). It is `leviProjection` of \((s)^e\) composed with `redJ0`, with the
  blocks indexed by `Fin e` (`blockRepeatIndex`).

Let \(\zeta \in GL_{m+1}(F)\) be Waldspurger's element (IV 1, printed
p. 862), which is `iwahoriRotation`. It has ones on the superdiagonal and
\(\varpi\) in the lower left corner. Write \(\lambda\) for
`blockLeviReduction`. `parahoricBlockReduction` proves
`ParahoricBlockReductionStatement`: for a nonarchimedean local field \(K\)
and \(m + 1 = es\) with \(s > 0\),

1. block \(j\) of \(\lambda(g)\) has entry \((a, b)\) equal to the residue
   `resF` of the entry \(g_{js + a,\, js + b}\);
2. \(\lambda\) is surjective onto \(GL_s(k)^e\);
3. for every block shape \(\alpha\) of \(s\), \(I_{\alpha^e} \subseteq
   I_{(s)^e}\), and an element \(g\) of \(I_{(s)^e}\) lies in
   \(I_{\alpha^e}\) exactly when every block of \(\lambda(g)\) lies in
   \(P_\alpha(k)\). Here \(\alpha^e\) is `repeatShape α e`;
4. for \(d \ge 0\) and \(g, h \in I_{(s)^e}\) with
   \(h = \zeta^{sd} g \zeta^{-sd}\), block \(j\) of \(\lambda(h)\) is block
   \(j + d \bmod e\) of \(\lambda(g)\). The rotation is
   `finRotate e ^ d`.

These are the facts about \(I' = I_{(n/e)^e}\) used in the proof of the
lemma in Waldspurger, *Sur les intégrales orbitales tordues pour les
groupes linéaires : un lemme fondamental*, V 7 (printed pp. 872–873), with
\(n = m + 1\) and \(n/e = s\). The source identifies \(I'/I'_1\), where
\(I'_1\) is the first congruence subgroup of \(I'\), with
\(GL(n/e, \mathbb F_q)^e\). It uses that \(I_{\alpha^e}/I'_1\) corresponds
to \(P(\alpha, \mathbb F_q)^e\), and it computes how conjugation acts on
the sets \(\zeta^{nd/e} A\) for \(A \in I'/I'_1\). Here the map
\(\lambda\) is used directly: the module does not identify its kernel with
\(I'_1\). The module states parts 1–3 for any field with a valuation
(`ValuativeRel`). The case \(d = 1\) of part 4
(`blockLeviReduction_rotation`) needs in addition only an irreducible
element \(\varpi\) of the ring of integers. Part 4 for general \(d\) uses
that \(\zeta^{s}\) normalizes \(I_{\alpha^e}\), which the module
`RepeatedBlockShape` proves for nonarchimedean local fields.

## Proof

`index_blockRepeat` shows that position \(a\) of block \(j\) of \((s)^e\)
is the coordinate \(js + a\). The proof uses `BlockShape.indexEquiv_val`
and `startN_repeatShape_mul`. Part 1 (`blockLeviReduction_apply`) follows
from `leviProjection_apply`, `coe_redJ0` and `red_apply_resF`.

For part 2 (`blockLeviReduction_surjective`), take the block diagonal
element of the standard parabolic subgroup with the given blocks
(`leviInParabolic`). Lift it to \(GL_{m+1}(\mathfrak o)\) by
`IntegralReduction.reduction_surjective`. The lift lies in \(I_{(s)^e}\)
by `red_mem_parabolic_iff`, and `leviProjection_section` gives its blocks.

For part 3, `Langlands.Geometric.mem_parabolic_iff_blockIndex` describes the standard
parabolic subgroup of a shape \(\gamma\). It consists of the invertible
matrices whose entry \((x, y)\) vanishes whenever the block of \(y\) comes
before the block of \(x\). The coordinate \(x\) lies in block
\(\lfloor x/s \rfloor\) of \((s)^e\) (`blockIndex_blockRepeat`). By
`blockIndex_repeatShape` it lies in block
\(\lfloor x/s \rfloor t + i(x \bmod s)\) of \(\alpha^e\). Here \(t\) is
the number of blocks of \(\alpha\) and \(i(c)\) is the block of
\(\alpha\) that contains \(c\). Since \(i(c) < t\), these block numbers
compare lexicographically: first \(\lfloor x/s \rfloor\), then
\(i(x \bmod s)\). By `red_mem_parabolic_iff`, \(g \in I_\gamma\) exactly
when its reduction lies in \(P_\gamma(k)\). This gives the inclusion
`J0_repeatShape_le_blockRepeat`. For `mem_J0_repeatShape_iff`, let \(g\)
be in \(I_{(s)^e}\). The entries of its reduction with
\(\lfloor y/s \rfloor < \lfloor x/s \rfloor\) vanish already. When
\(\lfloor x/s \rfloor = \lfloor y/s \rfloor = j\), the entry \((x, y)\) is
the entry \((x \bmod s, y \bmod s)\) of block \(j\) of \(\lambda(g)\).

For part 4, `iwahoriRotation_pow_conj_apply` computes the entries of a
conjugate. For \(r \le m + 1\),
\[
  (\zeta^r g \zeta^{-r})_{x y}
    = \varpi^{\epsilon(x) - \epsilon(y)}\, g_{x', y'} .
\]
Here \(x'\) is \(x + r\) reduced modulo \(m + 1\) (`shiftCoord`), and
\(\epsilon(x) = 1\) exactly when \(x + r \ge m + 1\) (`shiftExponent`).
`rotationUnit_pow_apply` gives the coordinates of \(\zeta^r v\). Since the
shift is injective (`shiftCoord_injective`), this gives
\(\zeta^{-r} e_y = \varpi^{-\epsilon(y)} e_{y'}\). The formula then follows
by reading off column \(y\). For \(r = s\), the shift moves position \(a\)
of block \(j\) to position \(a\) of block \(j + 1 \bmod e\)
(`shiftCoord_blockCoord`). Two coordinates of one block have the same
exponent (`shiftExponent_blockCoord`), so the powers of \(\varpi\) cancel
on the diagonal blocks. This proves `blockLeviReduction_rotation`.
`iwahoriRotation_pow_mul_conj_mem_J0_repeatShape_iff` shows by induction
on \(d\) that \(\zeta^{sd}\) normalizes \(I_{\alpha^e}\), starting from
`iwahoriRotation_pow_conj_mem_J0_repeatShape_iff`. Then
`blockLeviReduction_rotation_pow` follows by induction on \(d\), with the
intermediate conjugate \(\zeta^{s(d-1)} g \zeta^{-s(d-1)}\) in
\(I_{(s)^e}\).
