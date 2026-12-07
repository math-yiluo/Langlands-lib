# Euler–Poincaré functions on the Lie algebra of an inner form of `GL_n`

Let `F` be a characteristic-zero nonarchimedean local field with residue field of order `q`,
and let `B ≅ M_m(D)` be a central simple `F`-algebra of reduced degree `n = m d`, where `D` is a
central division algebra of index `d` (`D = F` is allowed). The unit group `Bˣ = GL_m(D)` carries
`reducedTraceUnitHaar F B ψ`: the measure `|Nrd g|^{-n} dx`, where `dx` is self-dual for
`(x, y) ↦ ψ(Trd(xy))`.

## Definitions

- `normOneUnits F T`: for a finite field extension `T/F`, the units `x` of `T` whose norm
  `N_{T/F}(x)` has valuation one. These are the units `𝒪_Tˣ` of the integral closure of `𝒪[F]`
  in `T`, because the absolute value of `F` extends to `T` as `|N_{T/F}(·)|^{1/[T:F]}`.
- `ellipticTorusCentralVolume F T μT`: the real number `μT(𝒪_Tˣ) · [Tˣ : Fˣ 𝒪_Tˣ]`. For the
  Haar measure `μ_Z` on `Fˣ` with `μ_Z(𝒪[F]ˣ) = 1`, it is the volume of `Tˣ/Fˣ` for the
  quotient measure `μT/μ_Z`: the subgroup `Fˣ 𝒪_Tˣ / Fˣ ≅ 𝒪_Tˣ / 𝒪[F]ˣ` has volume `μT(𝒪_Tˣ)`
  and index `[Tˣ : Fˣ 𝒪_Tˣ]` in `Tˣ/Fˣ`.

## Statement

`LieAlgebraEulerPoincareFunctionStatement` says: for every `F`, every nontrivial unitary additive
character `ψ` and every `n > 0` there is a complex number `K ≠ 0` such that

1. if `ψ` has conductor `𝒪[F]`, that is, `{x : ψ(x 𝒪[F]) = 1} = 𝒪[F]`, then
   `K = q^{n(n+1)/2} / (n (q^n - 1))`;
2. for every central simple `B ≅ M_m(D)` of reduced degree `n`, there is a Schwartz–Bruhat function
   `f` on `B` with `f(0) = (-1)^{m-1} K` and the following property. Let `T/F` be a field of degree
   `n`, `i_B : T → B` an `F`-algebra embedding, `b` a generator of `T`, and `Y = i_B(b)`. Give the
   centralizer `C` of `Y` in `Bˣ` the image of a Haar measure `μT` on `Tˣ`, and give `C\Bˣ` the
   quotient measure `ν` compatible with `reducedTraceUnitHaar F B ψ`. Then for every `s ∈ Fˣ`
   such that `s b` is integral over `𝒪[F]` (its minimal polynomial over `F` has coefficients in
   `𝒪[F]`), the orbital integral of `f` at `s Y` satisfies

   `O_{sY}(f) · ellipticTorusCentralVolume F T μT = 1`.

The orbital integral at `s Y` is written as the orbital distribution at `Y` of the dilated
function `scalarDilation s⁻¹ f = f(s ·)`, so that the centralizer and its measures are those of
`Y`. The product form `O · vol = 1` records that the volume is finite and nonzero.

The constant `K` depends on `F`, `n` and `ψ` only, not on `m` or `D`. So the values at `0` of
the functions on `M_n(F)` and on `M_m(D)` differ by the sign `(-1)^{n-m}`, while their orbital
integrals at integral regular elliptic elements of a common torus agree. The constant depends on
the normalization `μ_Z(𝒪[F]ˣ) = 1` of the centre, which is built into
`ellipticTorusCentralVolume`; rescaling `μ_Z` rescales `f` and `K` by the same factor.

## Origin

The function is the Lie-algebra form of Kottwitz's Euler–Poincaré function. For hereditary
`𝒪[F]`-orders `𝔄` of `B` with normalizer `𝔎(𝔄)` and `𝒪_D`-period `e(𝔄)`,

  `f = Σ_{𝔄 mod Bˣ} (-1)^{e(𝔄)-1} vol(𝔎(𝔄)/Fˣ)^{-1} · 1_𝔄`.

Its value at `0` is the Euler–Poincaré constant of `GL_m(D)`, and its orbital integral at an
integral regular elliptic element is `vol(Tˣ/Fˣ)^{-1}` times the alternating count of the
hereditary orders containing that element, which is `1`. The route, its four blocks and the
computation of `K` are described in the note
`notes/harmonic-analysis/inner-form-identity-germ-euler-poincare.md`.

Sources for the group form and the measures:

- P. Schneider and U. Stuhler, *Representation theory and sheaves on the Bruhat–Tits building*,
  Publ. Math. IHÉS 85 (1997), §III.4, printed p. 135 (the Euler–Poincaré function, whose value
  at `1` is the Euler–Poincaré constant) and Lemma III.4.10, printed p. 141 (its orbital
  integrals at regular elliptic elements).
- J. D. Rogawski, *Representations of GL(n) and division algebras over a p-adic field*, Duke
  Math. J. 50 (1983): the measure normalization, printed pp. 175–176; Lemma 3.1, printed p. 176
  (volumes of the maximal compact subgroups under these measures); the common Haar measure on the
  centre, printed p. 177; Theorem 2.2, printed p. 171 (the sign of the elliptic identity germ is
  the parity of the split rank of `G/Z`, which is `m - 1` for `GL_m(D)`).
- C. J. Bushnell and A. Fröhlich, *Non-abelian congruence Gauss sums and p-adic simple algebras*,
  Proc. London Math. Soc. (3) 50 (1985), §1.2, printed pp. 213–216 (hereditary orders of
  `End_D(V)` and lattice chains).

The explicit value of `K` is derived, not quoted. Under the normalizations above, the facet sum
gives `f(0) = E_m(q^d) / (n · vol(I))` with `I` the standard Iwahori subgroup of `GL_m(D)`,
`vol(I) = q^{-m² d(d-1)/2} (q^d - 1)^m q^{-d m(m+1)/2}`, and
`E_m(Q) = (-1)^{m-1} (Q - 1)^m / (Q^m - 1)`. The exponents combine to `q^{n(n+1)/2}` for every
`d`. For `m = 1` the function is `vol(Dˣ/Fˣ)^{-1} 1_{𝒪_D}` and the value is checked directly:
`vol(Dˣ/Fˣ) = n · q^{-n(n-1)/2} (1 - q^{-n})`.

The positive-characteristic case is excluded only because the Library's compactness result for
elliptic centralizers, `ellipticCentralizerCompact`, assumes characteristic zero.
