# Normalization of the tame finite-place splitting

Let \(K\) be a number field containing a primitive \(n\)-th root of unity,
let \(r \ge 2\), and let \(v\) be a finite place with \(|n|_v=1\).
At each tame place \(w\), assume a homomorphic section of the Steinberg pushout
over \(\mathrm{SL}_{r+1}(\mathcal O_w)\) with the prescribed projection.
At every place, assume the kernel character sends each Steinberg torus defect
to the inverse of `kpNumberFieldPlacePairing` on its two arguments.
With these hypotheses, `kpFiniteTameSplitData` satisfies
`IsKPNormalizedIntegralSplitData` in `WeilHilbertSymbol.kpFinitePlaceLocalCocycle`.

The Library constructs the level-normalized cocycle from the supplied
special-linear sections. The comparison uses the three restrictions in
Kazhdan and Patterson's *Metaplectic forms*, Proposition 0.1.3, p. 44,
and the use of the canonical lift at almost all places in §0.2, pp. 49–51.

The coefficient map sends the section of the level-normalized extension to
the coefficient of the supplied splitting on the determinant embedding,
carried to the roots of unity of the completion. The tame degree is invertible
in the valuation ring. After coefficient transport,
`tameIntegralSection_eq_of_splitting` identifies the supplied special-linear
splitting with `tameIntegralSection`. Its monomial restriction yields the
diagonal and permutation equalities. Its upper-unitriangular restriction
agrees with the canonical unipotent lift by uniqueness of the splitting of the
full upper-unitriangular subgroup.
