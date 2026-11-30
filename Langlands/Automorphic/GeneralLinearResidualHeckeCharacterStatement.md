# Spherical Hecke characters of the noncuspidal discrete spectrum of `GL_n`

`Langlands.Automorphic.DiscreteHeckeIsolation.GeneralLinearResidualHeckeCharacterStatement`
uses a number field `F : Type` with compact additive adele quotient and the canonical right
action on `L²([GL_{r+1}])`. Let `P` be an irreducible closed invariant subspace which is not
contained in the full almost-everywhere cuspidal subspace for the canonical measure. The
conclusion gives the following data.

- A family of actual positive-rank cuspidal classes `c j` indexed by `Fin m`, with `m > 1` and
  total rank `r + 1`. Every class has an attached spectral system `t j`, using actual cuspidal
  presentations whose factors and carriers lie in `Type`. The family retains repetitions.
- A spectral system `s` of rank `r + 1` whose Euler denominator polynomials agree away from a
  finite set with the products of those of the `t j`.
- At every finite place `p` outside the exceptional set of `s`, every algebra character `χ` of
  the spherical Hecke algebra of `GL_{r+1}(F_p)` with `HasSphericalHeckeCharacterOn` for the
  local restriction of `P` takes the `standardHeckeScalar` values of the eigenvalues of `s` at
  `p` on the standard double cosets `standardHeckeElement`. These use the mass-one Haar
  normalization and the positive square root of the residue cardinality.

The proposition does not assert that `P` has a nonzero spherical vector at `p`, and it does not
identify `P` with a Speh representation. It is weaker than
[`GeneralLinearResidualIsobaricHeckeDataStatement`](GeneralLinearResidualIsobaricHeckeDataStatement.md),
which also asserts the existence of the spherical character. Together with Jacquet–Shalika
recovery of the cuspidal constituents, this weaker form suffices to separate `P` from a
cuspidal representation with the same spherical Hecke characters at almost all places.

## Mathematical source

The `K`-finite vectors of `P` form an automorphic representation (Getz–Hahn, Theorem 6.6.4).
By Langlands's cuspidal support theorem, an irreducible automorphic representation is a
constituent of a representation induced from a cuspidal representation `σ_1 ⊗ … ⊗ σ_m` of a
standard Levi subgroup. At almost every place its local component is the unramified
constituent of the induced representation, whose Satake parameter is the union of those of the
`σ_{j,p}`. If `P` is not cuspidal, the forms of `P` have nonzero constant terms and the Levi
subgroup is proper, so `m > 1`. The standard spherical Hecke operators act on a spherical
vector by the elementary symmetric functions of the Satake parameter, scaled by powers of the
square root of the residue cardinality.

- R. P. Langlands, *On the notion of an automorphic representation. A supplement to the
  preceding paper*, Proc. Sympos. Pure Math. 33, part 1 (1979), 203–207.
  `langlands-1979-notion-automorphic-representation`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, Lemma 1, p. 203 (PDF
  p. 198), and Proposition 2 with its proof, pp. 204–205 (PDF pp. 199–200).
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 6.6.4, p. 172
  (PDF p. 186), and Theorem 10.7.1. The identification of a spherical representation by its
  Hecke character is Proposition 7.1.2, p. 184 (PDF p. 197).
