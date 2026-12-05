# Non-elliptic stable classes of the Harris group are single real classes

Module `Langlands.Shimura.PEL.HarrisNonEllipticSingleClass`.

For the Harris group `G` (the real points of the similitude group of the involution
`D.rationalInvolution`), with the vocabulary of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`:
the matrix of a point `γ` at a real place `τ` is `pointMatrices D C γ τ`, a similitude of the
Hermitian form `J_τ = signatureMatrix n r_τ` with `r_τ = n - 1` at the distinguished place
`C.distinguished` and `r_τ = n` elsewhere, with multiplier `ν(γ)`.

At a non-elliptic semisimple point the eigenvalues of the matrix at the distinguished place
include one, `z`, with `|z|² ≠ ν(γ)`. The linear algebra of
`Langlands.Shimura.Unitary.SignatureSimilitudeFrame` then shows that the real conjugacy class
of such a point is determined by its eigenvalues: its stable class is a single real class.
The signatures give the single-class property used in the proof of non-elliptic
vanishing associated to Kottwitz's Lemma 3.1 (*On the λ-adic representations
associated to some simple Shimura varieties*, 1992, printed p. 659).

## Contents

- `conjTranspose_pointMatrices_similitude`: `(P γ τ)ᴴ J_τ (P γ τ) = ν(γ) J_τ`, from the
  Library's `pointMatrices_similitude` and
  `conjTranspose_mul_signature_mul_of_similitude`.
- `normSq_eq_multiplier_of_ne_distinguished`: at a place other than the distinguished one
  the form is definite, so each root `z` of the characteristic polynomial of a semisimple
  point satisfies `|z|² = ν(γ)` (`normSq_eq_of_definite` applied to an eigenframe).
- `exists_root_distinguished_of_not_isElliptic`: a semisimple point that is not elliptic
  (`IsElliptic` fails) has, at the distinguished place, a root `z` with `|z|² ≠ ν(γ)`; by
  the previous item the failure of ellipticity can only happen there.
- `isConj_of_isStablyConjugate_of_not_isElliptic` (**single class**): if `γ` is semisimple
  and not elliptic and `δ` is stably conjugate to `γ`, then `γ` and `δ` are conjugate in
  `G`. Proof: stable conjugacy gives, at each place, a complex matrix conjugating the two
  matrices (`isConj_pointMatrixUnitAt_of_isStablyConjugate`), and the multipliers agree
  (`multiplier_eq_of_isStablyConjugate`). At each place `exists_signatureUnitary_semiconj`
  replaces it by a matrix of the unitary group of `J_τ`: at the places other than the
  distinguished one the form is definite, and at the distinguished one the root of the
  previous item is used. The Library's `isConj_of_placewise_signatureUnitary` assembles the
  placewise unitary matrices into a point of `G` conjugating `γ` to `δ`.
- `orbitalIntegral_eq_zero_of_isRegularSemisimple`: if a function `f` has vanishing stable
  orbital integrals at the regular semisimple non-elliptic points
  (`HasRegularNonEllipticVanishing D C μ f`), then at such a point `γ` the orbital integral
  `orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f)` vanishes for every family
  of orbital measures `O : OrbitalMeasures D C μ γ c` with `c > 0`. Proof: by the single
  class theorem, `γ` alone, with the orbital measures `O`, forms a `StableClassMeasures`
  structure (the compact-form field is vacuous since `γ` is not elliptic); its stable orbital
  integral is `centralizerSign D C γ` times the orbital integral, and the sign is a power of
  `-1`, hence nonzero.
