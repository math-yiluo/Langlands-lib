# Finite order smooth profiles for the two rank-one Cartan lines

`Langlands.RealReductive.RankOneOrbitalProfileStatement` concerns a smooth
compactly supported function `φ` on `E × (ℝ × ℂ)`, where `E` is any
finite-dimensional real normed space. Write `O(k,p)` for
`rankOneNormalizedOrbitIntegral 1 p (fun z => φ (k,z))` from
`Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit`.
For each natural number `n` the statement asks for two complex functions
`A, B` of class `Cⁿ` at zero on `E × ℝ` such that near `(0,0)`, for `t ≠ 0`,

- `t O(k,(t,0)) = A(k,t) + 1_{t>0} B(k,t²)`,
- `|t| O(k,(0,|t|)) = B(k,−t²)`.

The functions and the neighborhood may depend on `n`. The formula makes
no claim about the orbital integral at zero. In particular, continuation
in the squared parameter here requires only finite differentiability.

## Origin and normalization

This is an internal Lie algebra calculation motivated by the two-Cartan
jump in Knapp, *Representation Theory of Semisimple Groups* (1986), §XI.3,
(11.34)–(11.36), printed p. 398. Knapp treats group integrals for
`SL(2,ℝ)` with his own Haar constants. Here the fiber measure of
`rankOneQuadraticForm (-1) (x,z) = x² − |z|²` is half of axial times
angular Lebesgue measure. `rankOneOrbit_elliptic` selects the sheet
`x/t ≥ 1`, and `rankOneOrbit_split` gives the whole level `−t²`. The
factor `1/|t|` in `O` cancels against the magnitude of the multiplier,
leaving a minus sign on the negative elliptic sheet.

To see the form of the assertion, let `G(k,x,r²)` be half the angular
integral of `φ(k,x,r exp(iθ))`. This integral is even in `r` by the
half-turn. It extends in the squared radius through zero to any prescribed
finite order. Indeed, Taylor expansion in `r` has only even powers, and
applying `(2r)⁻¹ ∂ᵣ` to the remainder up to `n` times still gives a term
tending to zero if the polynomial is taken through degree `2n`. The
same argument applies after parameter derivatives. On negative squared
radii use the polynomial. Choose `R` larger than the axial support and
write `G` also for such an extension. The suggested profiles are

`A(k,t) = −∫_{−R}^t G(k,x,x²−t²) dx`,

`B(k,s) = ∫_{−R}^R G(k,x,x²−s) dx`.

For `t>0` their sum leaves the interval `[t,R]`. For `t<0` the negative
of the integral on `[−R,t]` is already `A`. On the split side the squared
radius is `x²+t²` throughout. Thus all values of the extension at negative
squared radius cancel from the required formulas. This module states the
profile assertion and does not prove it.

Source `knapp-1986-representation-theory-semisimple-groups`, SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`,
§XI.3, printed p. 398.
