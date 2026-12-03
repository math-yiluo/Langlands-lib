# The Hasse principle for the Harris unitary group

`totallyRealUnitaryHasseKernel` proves that a cocycle on a finite Galois cover of the totally
real field is trivial if it is trivial after pullback to every completion. The coefficient
group is the unitary group of the actual central simple algebra with involution. This is the
unitary case of the Hasse principle used in Clozel, *Représentations galoisiennes associées
aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Lemma 4.2,
printed p. 121.

1. Noncommutative Hilbert 90 gives a primitive `b` of the cocycle in the ambient units over
   the splitting field. Since the cocycle values are unitary, the unit `b⁻¹ σ(b⁻¹)` is fixed
   by the coefficient automorphisms. `UnitaryGramDescent` records `b` and the corresponding
   symmetric unit `y` of the base algebra.
2. At a completion `K`, take a comparison field finite Galois over `K` containing a copy of
   the original field cover. A local unitary primitive `c` has the same coboundary there as
   the extension of `b`, so `c⁻¹ b` descends to an ambient unit over `K`. The inverse of this
   unit satisfies `x σ(x) = y` after scalar extension to `K`. The proof uses injectivity of
   coefficient extension to check the equality over `K` itself.
3. Landherr's theorem, `numberFieldLandherr`, produces a global solution `x` of the symmetric
   unit equation from the solutions at all completions. Then `b x` is unitary and retains the
   original coboundary, since `x` is defined over the base field.

`rationalUnitaryHasseKernel` proves the corresponding assertion for a finite field cover of
`ℚ` and `D.rationalUnitaryGroupScheme`. The Weil restriction isomorphism identifies its
cocycles with those on the restricted unitary group. The transfer to the totally real field
preserves local triviality and can be tested after refinement by a finite Galois field cover.
Triviality after that refinement descends to the original rational cover.
