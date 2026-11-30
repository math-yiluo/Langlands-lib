# Proof: the spherical Hecke character of an irreducible summand of `L²([GL_n])`

Module `Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterProof`, namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`.

The theorem `generalLinearL2SphericalHeckeCharacter` proves
`GeneralLinearL2SphericalHeckeCharacterStatement` (module
`Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterStatement`), unchanged: for a number
field `F : Type`, `r : ℕ`, a finite place `p` of `F` and an irreducible subrepresentation `P` of
the right regular representation `canonicalL2RightAction` of `GL_{r+1}(𝔸_F)` on canonical
`L²([GL_{r+1}])` containing a nonzero vector fixed by `GL_{r+1}(𝒪_p)` under
`canonicalL2LocalAction F r p`, there is a character `χ` of
`Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r` with
`HasSphericalHeckeCharacterOn (canonicalL2LocalAction F r p) P χ`.

| Declaration | Kind | Source |
| --- | --- | --- |
| `generalLinear_adelic_eq_mul_ofPlace` | theorem (proved) | internal |
| `generalLinearL2SphericalHeckeCharacter` | theorem (proved) | proves `GeneralLinearL2SphericalHeckeCharacterStatement` |

## Statements

Write `ι` for the homomorphism `(ofPlace F _ (.inr p)).comp e.symm.toMonoidHom` from
`FiniteLocalGL F (r + 1) p = GL_{r+1}(F_p)` to the adelic points of
`GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)`, where `e` is
`GroupScheme.GeneralLinear.affinePointsEquiv` at the completion `placeCompletion F (.inr p)` and
`ofPlace` inserts a point at the place `p` (with component `1` elsewhere). This `ι` is the
homomorphism through which `canonicalL2LocalAction F r p` restricts `canonicalL2RightAction`.

- `generalLinear_adelic_eq_mul_ofPlace F r p a`: every adelic point `a` is `b * ι g` with
  `g ∈ GL_{r+1}(F_p)` and `b` commuting with `ι g'` for every `g' ∈ GL_{r+1}(F_p)`.
- `generalLinearL2SphericalHeckeCharacter : GeneralLinearL2SphericalHeckeCharacterStatement`.

## Proofs

*`generalLinear_adelic_eq_mul_ofPlace`.* Let `c = atPlace F _ (.inr p) a` be the component of `a`
at `p`, and take `b = a * (ofPlace c)⁻¹` and `g = e c`. Then `b * ι g = a`, since `ι (e c) =
ofPlace c`. To see that `b` commutes with `ι g'`, compare the components at each place `i`
(`ext_atPlace`): at `i = p` the component of `b` is `c * c⁻¹ = 1` (`atPlace_ofPlace_same`); at
`i ≠ p` the component of `ι g'` is `1` (`atPlace_ofPlace_of_ne`). In both cases one factor has
component `1`.

*`generalLinearL2SphericalHeckeCharacter`.* The statement is an instance of the general theorem
`Langlands.Hecke.exists_cornerCharacter_of_isIrreducibleSubrepresentation` (module
`Langlands.Representation.Hecke.UnitaryCornerCharacter`), with

- `G = GL_{r+1}(F_p)`, Hausdorff by `canonicalGeneralLinearT2Space` of the `p`-adic field
  `CompletionPadic.padicField p`;
- `μ = Unramified.sphericalHaar`, the Haar measure giving `K = GL_{r+1}(𝒪_p)` mass one, and
  `K = Unramified.sphericalOpenSubgroup` with `Unramified.sphericalOpenSubgroup_isCompact`; the
  corner algebra for these data is `Unramified.SphericalHeckeAlgebra` by definition;
- `A` the adelic points, `σ = canonicalL2RightAction`, which preserves the inner product
  (`RestrictionSplitCentre.inner_canonicalL2RightAction`), and `ι` as above, so that
  `σ.comp ι = canonicalL2LocalAction F r p`;
- the decomposition `hgen` given by `generalLinear_adelic_eq_mul_ofPlace`;
- the commutativity of the corner algebra given by `Unramified.sphericalHeckeAlgebra_mul_comm`;
- the hypotheses `hP` (irreducibility) and `hx` (a nonzero `GL_{r+1}(𝒪_p)`-fixed vector of `P`)
  of the statement, unchanged; `Correspondence.sphericalSubgroup` is the underlying subgroup of
  `Unramified.sphericalOpenSubgroup` (`Unramified.sphericalOpenSubgroup_toSubgroup`).

The conclusion of the general theorem is `HasSphericalHeckeCharacterOn` unfolded:
`smoothSphericalHeckeAction` is by definition the corner action `Hecke.cornerAction` on the smooth
part with the same `μ` and `K`. So the term proof closes the goal directly.

The general theorem proves the four steps of the argument in the Markdown page of the statement
module for an abstract group `A`: the operators of the double cosets and the translations by the
elements `b` above act on the closed space of `K`-fixed vectors of `P`; together with their
adjoints they form a self-adjoint irreducible set; the Hecke operators commute with this set; and
Schur's lemma for a self-adjoint set (`Langlands.Analysis.exists_eq_scalar_of_commute_of_star_mem`,
module `Langlands.Representation.Unitary.SelfAdjointCommutant`) makes them scalars. Two
differences from that outline: the adjoint of the operator of `K g K` is computed as
`μ(K g K) / μ(K g⁻¹ K)` times the operator of `K g⁻¹ K`, which does not use unimodularity; and the
dichotomy for closed invariant subspaces of the `K`-fixed vectors of `P` is proved with the closed
invariant subspace of the vectors whose translates are orthogonal to the orthogonal complement of
the invariant subspace, not with the projection onto the `K`-fixed vectors. The commutativity of the spherical Hecke
algebra is the Library's `Unramified.sphericalHeckeAlgebra_mul_comm`, which is proved by
Gelfand's trick: the inverse-transpose automorphism of `GL_{r+1}(F_p)` preserves the Haar measure
and maps every `g` into `K g⁻¹ K`.

## Sources

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, Theorem 5.5.2, p. 147
  (PDF p. 162): the unramified Hecke algebra is commutative. The paragraph before
  Proposition 7.1.2, p. 184 (PDF p. 197), defines the Hecke character of an unramified
  representation.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press, 2015.
  `folland-2015-abstract-harmonic-analysis-second`, SHA-256
  `c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`, Proposition 3.4,
  pp. 76–77 (PDF pp. 89–90), and Theorem 3.5 (Schur's lemma), p. 77 (PDF p. 90).
