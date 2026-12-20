# The pinned Levi action on the disconnected Levis of the even orthogonal group

The module `Langlands.Endoscopy.Classical.TitsEvenExtended` extends the chart action of
`TitsEvenAction` from the connected Levis of $\mathrm{SO}_{2m+2}$ to the Levis of the full
orthogonal group $\mathrm{O}_{2m+2}$ (`fullPoints m d` of `TitsEvenFull`). Those Levis are
disconnected when they contain the reflection ε. This is the determinant $-1$ case of the
based relative elements of AGIKMS §1.7, p. 24, with the reflection ε of §1.2, p. 24, and the
split coordinates of A.3, pp. 140–142. The declarations lie in the namespace
`Langlands.Endoscopy.ClassicalTits.Even`.

## Conjugation on extended Levis

`ExtendedBlockConjugates es et B z e ε g` says that conjugation by `g` in
$\mathrm{GL}_{2m+2}(F)$ does the following, for every `b : Bool`. It carries $y \cdot ε^b$,
where $y$ has coordinates `(x, h)` in the block chart `es`, to $y' \cdot ε^b$. Here $y'$ has
coordinates `B.act x` and `evenResidualAction z h` (the conjugate of $h$ by $ε^z$) in the
block chart `et`. The case `b = false` is `BlockConjugates` of `TitsEvenAction`.

`ExtendedWingConjugates es et B ε g` is the same condition for wing charts. Conjugation by
`g` carries $y \cdot ε^b$, where $y$ has coordinates `x` in the wing chart `es`, to
$y' \cdot ε^b$, where $y'$ has coordinates `B.act x` in the wing chart `et`.

## The statement

`ExtendedActionStatement` concerns a $p$-adic field $F$, $m$, and $d \in F^\times$. It asserts
that there is an element ε of `fullPoints m d` whose matrix is `epsilonMatrix m`, with the
following properties.

* **The Levis of $\mathrm{O}_{2m+2}$.** Take a standard flag $s$. An element $h$ of
  `fullPoints m d` lies in `fullM s` exactly when $h = x \cdot ε^b$ for some $x$ in the Levi
  `(standardParabolic F s).M` of $\mathrm{SO}_{2m+2}$ and some `b : Bool`. Here `b = true`
  is allowed only when $s$ has no wing or its last cut is $m$. So `fullM s` is the connected
  Levi together with ε in those cases, and it is the connected Levi otherwise. At the last
  cut $m$ the residual factor of the extended Levi is the full $\mathrm{O}_2$ of the binary
  plane.
* **The lifts fix ε.** Take a characteristic zero field $K$ and a root $r$ of $d$ in $K$.
  Let `a` be a signed permutation that fixes the last axis. Every `g` in `fullPoints m d`
  whose reading in `fullFrame m d r hr` is `matrix .even K a` commutes with ε. By the
  definition of `Levi.FullRelative`, this covers every signed permutation that is
  `FullRelative` between levels with `extended = true`, such as `fullLevel s r` for a flag
  without wing or with last cut $m$.
* **Block charts.** Take two flags $s$ and $t$, each without wing or with last cut $m$, with
  block charts `es` and `et` (`IsEvenBlockChart`). Let `Corresponds B z a` hold. Every `g`
  whose reading is `matrix .even K a` satisfies `ExtendedBlockConjugates` with ε.
* **Wing charts after the last cut $m$.** Take cuts `c` with `c.last = m` and `c'`. Take a
  wing $w$ with $w = r$ in $K$, and a wing $w'$ equal to $w$ (`o = 0`) or to $-w$ (`o = 1`),
  with wing charts `es` and `et` (`IsEvenWingChart`). Let `Corresponds B 0 a` hold, with `a`
  fixing the last axis. Every `g` whose reading is `matrix .even K a` for `o = 0`, or
  `matrix .even K (swapLast ∘ a)` for `o = 1`, satisfies `ExtendedWingConjugates` with ε.

## Relation to the connected statements

`ActionStatement` of `TitsEvenAction` gives, for the same data, an element `g` of
`fullPoints m d` with the prescribed reading. That element satisfies `BlockConjugates`,
resp. `WingConjugates`, and it lies in `special m d` exactly at even total parity. The
reading in `fullFrame` is injective, so this element is the only one with its reading. The
present statement adds the factor $ε^b$ on both sides. It applies at either parity, because
it does not restrict the component of `g`.

Here is where the commutation comes from. The definition of `matrix` in `TitsMatrix`
assigns to a signed permutation of type $D$ a monomial matrix with entries $\pm 1$. If the
permutation fixes the last axis, its matrix preserves the pair of middle split coordinates.
On that pair it acts by $c$ times the identity or $c$ times the exchange, with $c = \pm 1$.
`EpsilonStatement` of `TitsEvenFull` records that ε reads as the exchange of the two middle
axes, and an exchange commutes with both kinds of matrix.
