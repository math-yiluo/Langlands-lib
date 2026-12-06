# Rotated block shapes and conjugation of parahoric subgroups by powers of ζ

For a block shape \(C\) of \(n\) with \(t\) blocks and \(i \ge 0\),
`rotateShape C i` is the shape whose block \(j\) is block
\(j + i \bmod t\) of \(C\). In other words, it reads the blocks of \(C\)
cyclically, starting from block \(i\) (counted from zero). Its block sizes
are a permutation of those of \(C\) (`rotateShape_size_perm`).

Let \(\zeta \in GL_{m+1}(F)\) be Waldspurger's element (IV 1, printed
p. 862), which is
`iwahoriRotation`. It has ones on the superdiagonal and the uniformizer
\(\varpi\) in the lower left corner. `rotatedBlockParahoric` proves the
following. Let \(\alpha\) be a block shape of \(s\) with \(es = m + 1\) and
\(i\) at most the number of blocks of \(\alpha\). Let \(\beta\) be \(\alpha\)
read cyclically from block \(i\), and let \(a\) be the number of
coordinates in the first \(i\) blocks of \(\alpha\). Then:

* the block sizes of \(\beta\) are a permutation of those of \(\alpha\);
* for every \(g \in GL_{m+1}(F)\), \(\zeta^a g \zeta^{-a}\) lies in the
  parahoric subgroup \(I_{\beta^e}\) exactly when \(g\) lies in
  \(I_{\alpha^e}\). Here \(I_\gamma\) is `J0 F (blkOf γ)`, the preimage in
  \(GL_{m+1}(\mathfrak o)\) of the standard parabolic subgroup of
  \(\gamma\) over the residue field, and \(\alpha^e\) is `repeatShape`.

This is the conjugation \(I_{\beta^e} = \zeta^a I_{\alpha^e} \zeta^{-a}\)
in the proof of the lemma in Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental*, V 7 (printed
p. 872). In the source, \(\alpha = (\alpha_1, \dots, \alpha_t)\),
\(\beta = (\alpha_{i+1}, \dots, \alpha_t, \alpha_1, \dots, \alpha_i)\) and
\(a = \alpha_1 + \dots + \alpha_i\). The source uses this conjugation
for an \(i\) with \(a\) not divisible by \(r\). The theorem here allows
every \(i\).

## Proof

`startN_rotateShape` computes the block starts of the rotated shape. Add
the start \(a_C\) of block \(i\) of \(C\). The starts of blocks
\(i, i+1, \dots\) of \(C\) come first, and after the wrap come \(n\) plus
the starts of the first blocks of \(C\). The proof is by induction on the
block number. From this, `blockIndex_rotateShape_of_lt` and
`blockIndex_rotateShape_of_le` show the following. If \(b\) is the index
of the block of the rotated shape that contains coordinate \(l\), then the
block of \(C\) that contains \((l + a_C) \bmod n\) has index
\((b + i) \bmod t\): it is \(b + i\) before the wrap and \(b + i - t\)
after the wrap.

The lattice chain \(L^C\) of `compositionChain` assigns each coordinate a
jump, the number of blocks after its block. The coordinates of
\(\zeta^a v\) are \(\varpi^{\epsilon_k} v_{k + a \bmod n}\), with
\(\epsilon_k = 1\) exactly when the shift wraps. The comparison of block
indices therefore becomes a relation between the jumps of the two shapes
(`compositionJump_rotateShape`). For any two shapes whose jumps are related
in this way, `rotationUnit_pow_mem_compositionChain_iff_of_jump` shows that
\(\zeta^a\) maps \(L^C_j\) onto \(L^{D}_{j+i}\) for every \(j\). Then
`iwahoriRotation_pow_conj_mem_J0_iff_of_jump` shows that conjugation by
\(\zeta^a\) carries the order of \(L^C\) onto the order of \(L^D\). Hence it
carries the unit group of one onto the unit group of the other. These
unit groups are the parahoric subgroups by
`toLin_mem_unitFiltration_zero_compositionChain_iff`.

For repeated shapes, `rotateShape_repeatShape` shows that the rotation of
\(\alpha^e\) by \(i\) blocks is \(\beta^e\), by comparing block sizes. The
start of block \(i\) of \(\alpha^e\) is the start of block \(i\) of
\(\alpha\) (`startN_repeatShape`).
