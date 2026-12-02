# Elliptic triples for the Harris CM point count

`KottwitzTriple D p M` has three entries in the actual similitude groups.
The rational entry `γ₀` belongs to `G(ℚ)`, the away entry `γ` belongs to
`G(𝔸_f^p)`, and `δ` belongs to `G(M)`. In the point count for the `j`th
geometric Frobenius power at a place of the reflex field, `M` is the
unramified extension of degree `j` of the completed reflex field. The
coefficient automorphism `τ` is the arithmetic Frobenius of `M/ℚ_p`, and
the length `r` of `KottwitzTriple.norm` is `[M : ℚ_p]`. The definition
forms the ordered product `δ τ(δ) ⋯ τ^(r−1)(δ)` in `G(M)`.
`KottwitzTriple.norm_twistedConj` shows how it changes when `δ` is
replaced by `x⁻¹ δ τ(x)`. In the induction on the product length the
intermediate `τ^i(x)` cancel, leaving `x⁻¹ N(δ) τ^r(x)`. A full
period has `τ^r = 1`, giving ordinary conjugacy of the norms.

`IsElliptic` puts `γ₀` in the real points of a maximal torus of the
actual base change `G_ℝ`. It requires every real split subtorus of that
torus to be central in `G_ℝ`, which is ellipticity of the torus. Membership
in the torus also ensures semisimplicity. The comparison of real points
with scalar-extended similitudes uses `D.rationalAffinePointsEquiv`.
`KottwitzTriple.HasMatchingAwayComponents` compares the components of `γ`
at every place away from `p` to `γ₀`, by conjugacy in `G(ℚ̄_v)`.
`KottwitzTriple.HasMatchingNorm` compares the norm of `δ` to `γ₀` by
conjugacy in `G(ℚ̄_p)` after the supplied embedding of `M`.

`KottwitzTriple.IsEllipticTriple` combines these three conditions. The
parameter choices for `M`, `τ` and `r` come from the local test datum
when using the point count. This is the index for the simplified (5.1)
after using support of the local test function to drop condition (c) on
the class of `δ` in `B(G)`.

`KottwitzTriple.equivalenceSetoid` relates the rational entries by
`G(ℚ̄)`-conjugacy, the away entries by `G(𝔸_f^p)`-conjugacy and the
extension-field entries by `τ`-twisted conjugacy in `G(M)`. For semisimple
elements here the geometric centralizer is connected, so the geometric
conjugacies on rational and local points express stable conjugacy.
Reflexivity, symmetry and transitivity of the twisted relation use
conjugation by `1`, `x⁻¹` and `xy`, respectively. `EllipticClasses`
restricts the relation to `IsEllipticTriple` and forms its quotient.

## Sources

- R. E. Kottwitz, *Shimura Varieties and λ-adic Representations* (1990),
  §2, pp. 164–165, and §3, p. 171, give the real ellipticity, the geometric
  matching, and the conjugacy relations of the summation.
  `kottwitz-1990-shimura-varieties-lambda-adic-representations`,
  SHA-256 `f64cd2fe4e3e71b844e9787e12cef417d7df2b3417369fbe2c2ce8a50cc262e7`.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties* (1992), (5.1), pp. 661–662. The discussion of (a)–(c)
  specifies the classes of pairs, the cyclic norm, and the support argument
  for omitting (c). `kottwitz-1992-lambda-adic-simple-shimura`,
  SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
