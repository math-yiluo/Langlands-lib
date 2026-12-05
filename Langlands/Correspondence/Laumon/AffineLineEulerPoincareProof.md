# The Grothendieck–Ogg–Shafarevich formula on the affine line

`affineLineEulerPoincare` proves `AffineLineEulerPoincareStatement` for a bounded constructible
complex \(K\) on the affine line over a finite field \(k\), with coefficients at a prime
\(\ell\) different from the characteristic of \(k\). The formula is Laumon's proper-curve
formula (1987, (2.2.1.2), p. 156) applied to extension by zero, as in the proof of
Proposition (2.3.1.1), pp. 158–159.

The Lean proof applies `affineLineEulerPoincareReduction` to four theorems. The reduction
uses `adicEulerPoincare` on the extension by zero \(j_!K\) to the projective line, and
`localTermsStatement` supplies finite support for its total conductors. On the affine
chart, the reduction transports the residue degrees and stalk ranks, and uses
`openImmersionSheafSwan` to transport the Swan conductors. At the degree-one point at
infinity, the stalk of \(j_!K\) vanishes and `infinitySheafSwan` identifies the Swan
contribution with `infinitySwan k ℓ K` after taking the signed sum over the cohomology
sheaves. The rank term \(2r(K)\) on the projective line and the rank contribution
\(r(K)\) to the conductor at infinity leave \(r(K)\) in the affine-line formula.
