# Whittaker functionals on exceptional representations under inversion of the symbol

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerInverseSymbolStatement`
states the proposition `Langlands.KazhdanPatterson.KPExceptionalWhittakerInverseSymbolStatement`.
The module states the proposition and does not prove it.

## The statement

Let `F` be a nonarchimedean local field (`[ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F]`), `r n : ℕ` with `n` positive and `hn : (n : F) ≠ 0`,
`H : Fˣ →* Fˣ →* rootsOfUnity n F` a bimultiplicative pairing and `c : ℤ`. Let `hc` be a proof
that the kernel of `typeASteinbergProjection (r + 1) F` is central, and let `ψ` be a homomorphism
from that kernel to `rootsOfUnity n F` that sends every torus defect `typeASteinbergDefect α x y`
to `H⁻¹ x y`. With `hA` the proof that every element of `rootsOfUnity n F` has `n`-th power `1`,
the proposition asserts the following for all proofs `hσ'` and `hσ` of the diagonal formulas. Here
`hσ'` says that `steinbergKPCocycle hc ψ⁻¹ n hn hA H⁻¹ c` restricts on pairs of diagonal matrices
`(diagonalUnits t, diagonalUnits u)` to `torusPairing H⁻¹ c t u`. Likewise `hσ` says that
`steinbergKPCocycle hc ψ n hn hA H c` restricts to `torusPairing H c t u`.

`KPExceptionalWhittakerExistenceAtCover (steinbergKPCocycle hc ψ⁻¹ n hn hA H⁻¹ c) H⁻¹ c hn hA hσ'`
implies
`KPExceptionalWhittakerExistenceAtCover (steinbergKPCocycle hc ψ n hn hA H c) H c hn hA hσ`.

`KPExceptionalWhittakerExistenceAtCover` is the conclusion of Corollary II.2.6 of D. A. Kazhdan
and S. J. Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), p. 127) for one cover, as
defined in `Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement`: for
every local splitting, faithful coefficient character, exceptional inducing datum, lift of the
longest permutation, Haar measure, intertwiner given by the standard integral and nontrivial
additive character, the Whittaker functionals on the image of the intertwiner are nonzero when
`kpFreeDotOrbitImageCount (r + 1) n c` is positive and form a space of dimension `1` when it
is `1`. The cover built from `ψ⁻¹` and `H⁻¹` satisfies the defect hypothesis for `H⁻¹`, since
`ψ⁻¹` sends each torus defect to `(H⁻¹)⁻¹ x y`.

## Mathematical origin

The proposition records that Corollary II.2.6 does not depend on the choice between a symbol
and its inverse. At a finite place `v` of a number field, the Library's Hilbert pairing of the
Kazhdan–Patterson references, `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v`, is by
definition the inverse of the arithmetic Hilbert norm-residue pairing
`kpFinitePlaceArithmeticPairing hζ v`, and `KPExceptionalWhittakerExistenceCompletionStatement`
states the corollary for both pairings.

### The cover and its two normalizations

`steinbergKPCocycle hc ψ n hn hA H c` is a cocycle on \(\mathrm{GL}_{r+1}(F)\) in the
coordinates of a normalized Bruhat section. `steinbergKPCocycle_equiv` identifies its extension,
over the identity maps of the coefficients and of \(\mathrm{GL}_{r+1}(F)\), with the extension of
`kpPullbackCocycle (steinbergPushoutCocycle hc ψ) H c`. That cocycle is built in two steps:

- `steinbergPushoutCocycle hc ψ` is the cocycle on \(\mathrm{SL}_{r+2}(F)\) of the pushout of the
  central Steinberg extension along `ψ`, computed with a fixed section of the Steinberg projection;
- `kpPullbackCocycle σ H c` pulls `σ` back through `determinantEmbedding`,
  \(g \mapsto \operatorname{diag}(g, \det g^{-1})\), and multiplies the direct pullback by
  \(H(\det g, \det h)^{c+1}\).

So the exponent on the direct pullback is `c + 1`, not `c`. The exponent `c` belongs to the
normalization of Kazhdan and Patterson (§0.1, p. 41), who twist a previously constructed cover of
\(\mathrm{GL}_{r+1}(F)\), the cover with parameter `0`, by \(H(\det g, \det h)^{c}\). The
parameter-zero cover is the direct pullback times \(H(\det g, \det h)\). It already contains one
determinant factor, the Banks–Levy–Sepanski correction `blsPullbackCocycle` for the symbol `H⁻¹`.
Accordingly, `kpPullbackCocycle_apply` writes `kpPullbackCocycle σ H c` as
`blsPullbackCocycle σ H⁻¹` times `determinantTwist H c`. In the Bruhat coordinates of
`steinbergKPCocycle`, the theorem `twistedSectionCocycle_diagonal` of
`Langlands.Covering.KazhdanPatterson.BruhatTorus` uses the extra factor to cancel the determinant
factor \(H^{-1}\) coming from the section of \(\mathrm{SL}_{r+2}(F)\) on diagonal matrices. The
restriction to the diagonal is then `torusPairing H c`. This is the form of the diagonal formulas
`hσ` and `hσ'`.

### Inverting the coefficients

Replacing `(ψ, H)` by `(ψ⁻¹, H⁻¹)` inverts the pushout cocycle pointwise, since the same section
of the Steinberg projection is used. It also inverts the factor \(H(\det g, \det h)^{c+1}\). So
`kpPullbackCocycle (steinbergPushoutCocycle hc ψ⁻¹) H⁻¹ c` is the composite of
`kpPullbackCocycle (steinbergPushoutCocycle hc ψ) H c` with the inversion `ζ ↦ ζ⁻¹` of
\(\mu_n(F)\). Equivalently, in the normalization of Kazhdan and Patterson, both the parameter-zero
cover and the twist \(H(\det g, \det h)^{c}\) are composed with this inversion. The two extensions
are therefore isomorphic over \(\mathrm{GL}_{r+1}(F)\) by an isomorphism that inverts the
coefficients. `steinbergKPCocycle_equiv`, applied to both data, carries this isomorphism to the
extensions of the two covers in the statement. On the diagonal the two covers satisfy the
pointwise inverse formulas `hσ'` and `hσ`. Transport along the isomorphism identifies local splittings,
genuine representations for a faithful character `ε` with genuine representations for `ε⁻¹`,
exceptional inducing data, the intertwining integrals and the Whittaker functionals. So the
dimensions in the conclusion of the corollary agree for the two covers. This module does not
carry out the transport.
