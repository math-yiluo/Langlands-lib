# Matched sequences of central shifts

`LogGerm.PairedArcs` consists of a `ShiftArc` on each of two split tori
and an equality identifying the second sequence with the image of the
first under the monomial map with matrix $D$, at every index. This
construction is derived from the prime bound and the restriction of
logarithmic germs in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.6.1 (Hyp), p. 157, II.4.1, p. 300, and
II.4.6–8, pp. 306–309. It provides a way to compare two expansions by
evaluating them along a common sequence.

`Unramified.RestrictedCharacters.pairedArcs` takes the restriction data
`R` over a nonarchimedean local field of characteristic zero, with residue
characteristic $p$ satisfying $|B|+1<p$ for the absolute root index set
$B$. For $p\leq 5$ it also requires the source set $S$ of nonzero
restricted characters to be closed under negation.

* For $p>5$, `exists_line` applies the small-coordinate construction,
  using $|S|\leq |B|$. Otherwise $|S|\leq 3$. In that case two distinct
  opposite pairs would give four elements. For one pair, choose a
  coordinate on which the first character has a nonzero entry $d$.
  The corresponding basis vector pairs with both characters as $\pm d$.
  For the empty set one can take the zero direction and $d=1$.
* Each target character pulls back to an orbit norm or twice an orbit
  norm. Invariance identifies this with a multiple of a source character.
  Injectivity on real characters excludes a zero restriction. The orbit
  length is positive and at most $|B|$, so it is prime to $p$. If an
  orbit exists, the bound forces $p>2$, allowing the doubled factor too.
* `pushLine` sends the direction $w$ to $Dw$. Pairing with a target
  character multiplies a source pairing by the prime-to-$p$ factor just
  computed, so the multiplier $d$ can be kept unchanged. The scaled
  sequences therefore use the same parameter. `LogLine.map_scaledArc`
  gives the required equality on the tori.

No coordinate bound on the target characters enters this proof. The
sequences test expansions satisfying the `ShiftArc` error estimates.
The construction does not assert a pullback formula for arbitrary germs.
