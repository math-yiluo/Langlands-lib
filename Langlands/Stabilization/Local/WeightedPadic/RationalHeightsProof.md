# Affine heights and the pullback of imaginary parameters

`rationalHeights` proves `RationalHeightsStatement` by comparing the
realized logarithms, translating the ambient chart, and dualizing the
resulting additive projection. The source maps and normalizations are
those of `RationalHeights`.

## The two realized images

For either rational source, the kernel defining `invariantCharacters`
expresses exactly the equality defining `Weighted.FixedCharacter`.
In `compareImages`, evaluate a homomorphism in `heightLattice` at the
corresponding invariant characters. A point realizing the homomorphism
realizes this function under `Weighted.twistedLog`. Evaluation is
injective since every invariant character occurs, and surjective since
every element of the second image has a representative point. Both
charts have origin zero. Agreement on the heights of all points thus
also determines the additive equivalence uniquely.

In `rationalTwist` the left action is multiplication, so the inverse
chart at $\delta$ sends $m$ to $m/\delta$. Applying the additive
logarithm gives the difference of heights. For the full lattice with
dimension the integral rank of the image, `hasLatticeCoordinates`
applies `Weighted.heightLatticeLaws` using the connected reductivity
contained in the source data.

## Translating the ambient chart

Let $D,C$ be the original Levi and ambient charts, $e,g$ the two
lattice identifications and $c=g(C(z))$ the ambient coordinate of the
Levi origin. Put $p=\texttt{projectLinear}$ and write $H$ for
`projectHeight`. Additivity of $g$ and the definition of
`Weighted.leviHeight` give $g(H(x))=p(x)+c$. By
`Weighted.leviHeightLaws`, $H(e(D(m)))=C(j(m))$.

The chart $C'$ of `basedAmbient` satisfies $C'(u)+c=g(C(u))$ by
`basedAmbient_add`. Cancelling $c$ gives $C'(j(m))=p(e(D(m)))$.
The orbital chart uses translation zero and preserves the normalized
forms of `Weighted.sourceChart`, so its height at a regular point $j$
is $e(D(j.\mathrm{val}))$.

For a multiplier $b$ let $b'(y)=b(g^{-1}(y+c))$. Substituting $C'(u)$
recovers $b(C(u))$ and hence gives equality of the compact cutoffs on
every test, point by point. Substituting $p(x)$ gives $b(H(x))$.

## The dual map

`existsUnique_dualProjection` works for any additive $p\colon\Lambda\to\Gamma$
with full source lattice. Choose a real basis whose integral span is
$\Lambda$. Assign to its vectors the values of $p$ on the corresponding
integral basis. The resulting real-linear map $P$ restricts to $p$ by
equality on that integral basis.

A period $l$ for $\Gamma$ pulls back to a period for $\Lambda$ since
$(l\circ P)(x)=l(p(x))$ for $x\in\Lambda$. Thus `QuotientAddGroup.map`
induces $[l]\mapsto[l\circ P]$. The same evaluation identity gives the
required phase formula via `Spectral.phase_mk`. To prove uniqueness,
`realTorus_ext` uses `Complex.exp_eq_one_iff` on the difference of two
representatives multiplied by $i$. Equality of their phases at every
lattice point forces the difference to take values in $2\pi\mathbb Z$
there, exactly the quotient relation. Finally, `Spectral.spectralMeasure`
gives the unique probability additive Haar measure on the Levi torus.
