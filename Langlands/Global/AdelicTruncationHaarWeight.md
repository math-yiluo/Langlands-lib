# Coroot Haar weights

The regularized pairing `fam.regularizedPairing vol` of the truncation
estimate (module `Langlands.Global.AdelicTruncatedEisensteinPairing`) is the
sum over the standard indices `Q` of `vol Q` times the regularized cone
integral of the `Q`-th exponential polynomial. This module defines the
condition `IsTruncationHaarWeight` that fixes each weight `vol Q` by a Haar
measure identity. It proves that such weights exist and computes the
full-group weight.

## Fixed data

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of
finite type, with affine structure morphism, and `fam` a standard parabolic
family of `G`. The family contains the connected reductivity of `G`, the
maximal split torus `fam.T` with embedding `fam.i` and generic cocharacter
`fam.ν`, the relative coroots, and the minimal and full standard parabolics
`fam.bot` and `fam.top`. `K ⊆ G(𝔸)` is a subgroup with Iwasawa coverage
`P₀(𝔸) K = G(𝔸)` for `P₀ = fam.p fam.bot` (`hK : IsIwasawaCompact`). `M_G` is
the Levi subgroup `fam.M fam.top` of the full parabolic, and `dm`, `dg` are
the Haar measures `normOneRationalQuotientHaarMeasure` of the norm-one
rational quotients of `M_G` and of `G`.

## Definition

`fam.IsTruncationHaarWeight hK vol` says that for every standard index `Q`
the number `vol Q` is positive and the coordinate map
`fam.relativeCorootGroupCoordinates Q hK` (module
`Langlands.Global.AdelicRelativeCorootIwasawaMeasure`), which sends
`((n, (x, m)), k)` to `n · a_Q(x) · m · k` with `a_Q(x)` the point of the
relative split component of `Q` in coroot coordinates `x`, carries the
measure `vol Q · μ_Q` to the Haar measure `Measure.haar` of the norm-one
subgroup `G(𝔸)¹`. Here `μ_Q = fam.relativeCorootGroupMeasure Q hK` is the
product of the normalized Haar measure on the unipotent radical, Lebesgue
measure on the coroot coordinates with the inverse-modulus density
`fam.relativeSplitCoordinateDensity Q`, the Haar measure of the norm-one Levi
subgroup, and the probability Haar measure of `K`.

In Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics
426 (2023), 109107, the coefficient of the `Q`-th term is
`C_Q = vol(𝔞_Q^G / L_Q)`. It is defined at the beginning of §7 (p. 22) and
enters through (7.8) (p. 24) and (7.12) (p. 25). The Lebesgue measures are
fixed in (2.2) (p. 7), and the Haar measures are normalized compatibly with
them. In the Library the Haar measure on `G(𝔸)¹` is the fixed `Measure.haar`
and the coroot coordinates carry Lebesgue measure, so the coefficient comparing
the two normalizations is the number `vol Q` of the coordinate identity. This
is derived content; Delorme does not state the weights in this form.

## Theorems

1. `exists_isTruncationHaarWeight`: for every `fam` and every `hK`, some `vol`
   satisfies `fam.IsTruncationHaarWeight hK vol`.
2. `top_eq_inv_of_isTruncationHaarWeight`: if
   `fam.IsTruncationHaarWeight hK vol` and `t ∈ ℝ` satisfies
   `(dm univ).toReal = t · (dg univ).toReal`, then `vol fam.top = t⁻¹`.

## Proofs

1. For each `Q`, the theorem `relativeCorootIwasawaMeasure` gives a positive
   real number `c` (a nonnegative real with `0 < c`) such that the coordinate
   map carries `c · μ_Q` to `Measure.haar`. The coercion
   `ENNReal.ofReal c = c` rewrites this to the form of the definition, and
   choice over `Q` gives `vol`.
2. `relativeCorootIwasawaMeasure` at the full index gives `c₀ > 0` such that
   the coordinate map carries `c₀ · μ_G` to `Measure.haar`
   (`μ_G = fam.relativeCorootGroupMeasure fam.top hK`). It also gives the
   chart and shell identities from which `topCorootHaarNormalization`
   (module `Langlands.Global.AdelicTopCorootHaarNormalization`) concludes
   `c₀ = t⁻¹`. The weight condition gives the same identity with
   `vol fam.top`. Let `ν` be the image of `μ_G` under the coordinate map, and
   let `S` be a compact set with nonempty interior. Both identities give
   `vol fam.top · ν(S) = c₀ · ν(S) = haar(S)`. Since `0 < haar(S) < ∞`, `ν(S)`
   is neither `0` nor `∞`, so `vol fam.top = c₀ = t⁻¹`.

At `Q = G` the quotient `𝔞_G^G / L_G` is a point and Delorme's `C_G` is `1`.
Theorem 2 shows that in the Library's normalization the full-group weight is
the comparison constant `t⁻¹` between the Haar measures of the norm-one
quotients of `M_G` and of `G`.
