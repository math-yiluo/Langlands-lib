# Signed block maps and the pinned Levi action for even orthogonal groups

The module `Langlands.Endoscopy.Classical.TitsEvenAction` describes the relative signed
permutations between the standard Levis of the quasi-split $\mathrm{SO}_{2m+2}$ of `TitsEven`
by signed GL block maps (`BlockMap` of `TitsBlocks`). It also describes how their prescribed
matrices, in $\mathrm{O}_{2m+2}$ (`fullPoints` of `TitsEvenFull`), act on the Levi charts of
`Tempered.EvenLeviTopologyStatement`. This is the type $D$ case of the based relative
elements of AGIKMS §1.7, pp. 23–24, including the determinant $-1$ case on p. 24. It uses
the coordinates of A.3, pp. 140–142. The declarations lie in the namespace
`Langlands.Endoscopy.ClassicalTits.Even`.

## Block coordinates of a flag

For a standard flag $s$:

* `chartCuts s` is `s.cuts.finish` when the last axis lies in a GL block of the Levi. This
  happens when $s$ has a wing, or when $d$ is a square and the last cut is $m$; then the
  residual group is a split $\mathrm{SO}_2$, which is a GL block of width one. Otherwise
  `chartCuts s` is `s.cuts.widen`, followed by the residual axes.
* `turn s r` is the sign change `swapLast` of the last axis when $s$ is `Turned`, that is
  when its wing is $-r$; otherwise it is the identity. `turnParity s r` is $1$ or $0$
  accordingly.

`Corresponds B z a` relates a block map `B : BlockMap c d` between cuts of equal last cut,
a residual sign `z : ZMod 2` and a signed permutation `a` of $n$ axes:

* on the GL blocks, `a` satisfies `B.Matches`. Each source block goes to its target block,
  preserving order if unflipped. If flipped, it reverses order and changes all signs;
* every residual axis from `c.last` on is fixed, and only the last one changes sign, exactly
  when `z ≠ 0`. A nonzero `z` requires a residual axis.

## Exact range

`RangeStatement` concerns a field $F$ with $2 \neq 0$, a root $r$ of $d$ in an extension
$K$, and any two standard flags $s$ and $t$. A signed permutation `a` is relative from
`level s r` to `level t r` exactly when `turn t r ∘ a ∘ turn s r` corresponds to a block map
`B : BlockMap (chartCuts s) (chartCuts t)` and a residual sign `z`. These are unique, and
each admissible pair `(B, z)` arises from exactly one `a`. The number of sign changes of `a`
is even exactly when `B.parity + z + turnParity s r + turnParity t r = 0`.

For a nonsquare $d$, the Galois generator changes the sign of the last axis. Commuting with
it forces a relative permutation to fix that axis. For a square $d$ and last cut $m$ without
wing, the block coordinates `s.cuts.finish` are needed. Then the axis $m$ can be exchanged
with other GL blocks of width one.

## Action on Levi charts

`BlockConjugates F es et B z e g` says that conjugation by `g` in $\mathrm{GL}_{2m+2}(F)$
carries the block chart `es` of $s$ to the block chart `et` of $t$:

* on the GL blocks it acts by `B.act` with the trivial Galois automorphism, which is the
  pinned inverse transpose `glTwist` on flipped blocks;
* on the residual special orthogonal group it acts by `Tempered.evenResidualAction z`,
  conjugation by `EvenOrthogonal.epsilon` exactly when `z ≠ 0`.

`WingConjugates` is the analogue for the wing charts of two flags with wings, which have no
residual group.

`ActionStatement` asserts the following for every root $r$ of $d$ in a field $K$ of
characteristic zero.

* For two flags with block charts (no wing, or last cut $m$) and `Corresponds B z a`, there
  is `g` in `fullPoints m d` whose reading in `fullFrame m d r hr` is `matrix .even K a`. It
  lies in `special m d` exactly when `B.parity + z = 0`, and `BlockConjugates` holds.
* For a flag with wing $w$ with $w = r$ in $K$, and a flag with wing $w'$ equal to $w$
  (`o = 0`) or to $-w$ (`o = 1`), take wing charts and `Corresponds B 0 a`. There is `g` in
  `fullPoints m d` whose reading is `matrix .even K a` for `o = 0`, and
  `matrix .even K (swapLast ∘ a)` for `o = 1`. It lies in `special m d` exactly when
  `B.parity + o = 0`, and `WingConjugates` holds. For a square $d$ and last cut $m$,
  `EvenOrthogonal.StandardFlagStatement` asserts that the flags with and without wing have
  the same Levi. The wing charts therefore also give coordinates on the Levi of the flag
  without wing.
* On one flag with a block chart, take a signed block permutation
  `D : SignedBlocks s.cuts.width`. The signed permutation corresponding to
  `BlockMap.ofSelf D` with residual sign `D.parity` is relative and has an even number of
  sign changes. It has a lift in $\mathrm{SO}_{2m+2}$ with matrix `matrix .even K a`
  satisfying `Tempered.IsEvenBlockLift`.
* On one flag with wing $w$, with $w = r$ in $K$, take a signed block permutation of
  `c.finish` of even parity. The corresponding signed permutation is relative, has an even
  number of sign changes, and has such a lift satisfying `Tempered.IsEvenWingLift`.

The residual sign compensates the determinant of the flipped blocks. In split coordinates
the sign change of the last axis has the matrix exchanging the two middle axes. In rational
coordinates this is the reflection ε. Between opposite wings the same exchange relates the
two wing coordinates.
