# The spherical character of an unramified representation

Module `Langlands.BaseChange.SphericalCharacterPackage`, namespace `Langlands.BaseChange`. It
states `SphericalCharacterPackageStatement.{u, v}` and proves it as `sphericalCharacterPackage`.
It also proves the general lemma `twistedDistribution_eq_mul_of_integratedAction_eq_smul`.

## Statement

The data are:

- a prime `p`, a p-adic field `F : PadicField.{u} p` and a natural number `r`; the group is
  `G = GL_{r+1}(F)` with the topology of the local field `F`, and
  `K = GL_{r+1}(𝒪_F)` is `sphericalOpenSubgroup F r`;
- `μ = sphericalHaar F r`, the Haar measure on `G` with `μ(K) = 1`;
- the spherical Hecke algebra `SphericalHeckeAlgebra F r` of `K`-bi-invariant locally
  constant compactly supported complex functions on `G`, with convolution for `μ`; its unit
  `1` is the characteristic function of `K`;
- an irreducible admissible complex representation of `G`, given as an object
  `A : AutomorphicObject.{u, v} F r.succPNat`, with representation `ρ = A.obj.representation`
  on the space `A.obj`;
- a family `s : Eigenvalues (r + 1)` of `r + 1` nonzero complex numbers up to order, such
  that `HasSphericalHeckeSpectrum F A s` holds: the space of `K`-fixed vectors of `ρ` is
  nonzero and, for every `i`, the standard Hecke operator of the double coset
  `K ϖ^{(i)} K` acts on it by the scalar `standardHeckeScalar F s i`
  (that is, `q^{i(r+1-i)/2} e_i(s)`).

The statement is: there is a homomorphism of complex algebras
`χ : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ` such that

1. `IsSatakeCharacter F r s χ`: for every `i`, the value of `χ` on the characteristic
   function `standardHeckeElement F r i` of `K ϖ^{(i)} K` is `standardHeckeScalar F s i`;
2. for every `h : SphericalHeckeAlgebra F r`,

   ```lean
   Hecke.integratedAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth h.val =
     χ h • Hecke.integratedAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth
       (1 : SphericalHeckeAlgebra F r).val
   ```

   Here `Hecke.integratedAction μ ρ hρ f` is the operator `ρ(f) = ∫ f(g) ρ(g) dμ(g)` on the
   whole space of `ρ`. So the operator of a spherical function is its character value times
   the operator of the unit, which is the projection on the `K`-fixed vectors;
3. for every complex-linear endomorphism `T` of the space of `A` and every
   `h : SphericalHeckeAlgebra F r`,

   ```lean
   twistedDistribution (sphericalHaar F r) A.obj.representation A.property.2 T h.val =
     χ h * twistedDistribution (sphericalHaar F r) A.obj.representation A.property.2 T
       (1 : SphericalHeckeAlgebra F r).val
   ```

   Here `twistedDistribution μ ρ hρ T f` is the trace of the finite-rank operator
   `ρ(f) ∘ T`. So the twisted trace of a spherical function is its character value times the
   twisted trace of the unit. No condition is put on `T`, and neither side is divided by the
   other: the twisted trace of the unit may vanish;
4. if `ρ` is unitarizable (`IsUnitarizable`: it has an invariant positive definite Hermitian
   form), then for every `h : SphericalHeckeAlgebra F r`

   - `‖χ h‖ ≤ ∫ ‖h g‖ dμ(g)`, and
   - `χ (star h)` is the complex conjugate of `χ h`, where `star h (g)` is the complex
     conjugate of `h (g⁻¹)`.

The statement does not say that `χ` is unique; it is, because a Satake character at `s` is
unique (`IsSatakeCharacter.unique`, module `Langlands.BaseChange.UnramifiedHecke`).

The lemma `twistedDistribution_eq_mul_of_integratedAction_eq_smul` is the passage from the
second clause to the third, for any group: let `G` be a Hausdorff, locally compact, totally
disconnected topological group with its Borel σ-algebra, `μ` a left-invariant measure on `G`
that is finite on compact sets, `ρ` an admissible complex representation of `G`, `T` an
endomorphism of its space, `t` and `u` Schwartz–Bruhat functions on `G` and `c` a complex
number. If `ρ(t) = c • ρ(u)` as operators, then
`twistedDistribution μ ρ hρ T t = c * twistedDistribution μ ρ hρ T u`.

## Sources

The algebra `SphericalHeckeAlgebra F r` is commutative and acts on the line of spherical
vectors of an irreducible unramified representation by a character, which the Satake
isomorphism identifies with evaluation at the Satake parameter: Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §4.2,
printed p. 37 (the Satake isomorphism for the Hecke algebras `ℋ_E`, `ℋ_F`). The trace of a
spherical function on such a representation is then its character value. In the comparison
of trace formulas the representations are separated "by using their components at infinity
and their Hecke eigenvalues" (Chapter 1, §6.3, printed p. 55, before (6.2)), with unramified
test functions at almost all finite places. The statement here is a derived form of that
local input: the second clause is the identity of operators behind the trace identity, the
third clause keeps an arbitrary endomorphism `T` in the trace, as a twisted trace or the trace
of a tensor product over several places needs, and the fourth clause records
the two properties of the character of a unitarizable representation that a separation
argument for a family of Hecke eigenvalue systems uses.

## Proof

By `exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum` (module
`Langlands.BaseChange.UnramifiedHecke`) there is a Satake character `χ` at `s` such that every
`h` in the spherical Hecke algebra acts on the `K`-fixed vectors of `ρ` by the scalar `χ h`.

For the second clause, `Hecke.integratedAction_corner_eq_smul_unit` (module
`Langlands.BaseChange.ExternalSphericalTraceWeights`) turns this into an identity of
operators on the whole space: `ρ(h) = χ h • ρ(1)`, where `ρ(1)` is the projection on the
`K`-fixed vectors.

The third clause follows by `twistedDistribution_eq_mul_of_integratedAction_eq_smul`, whose
proof composes the two operators with `T` and uses that the trace of finite-rank operators is
linear.

For the fourth clause, take a nonzero `K`-fixed vector `x`; it is an eigenvector of `ρ(h)`
with eigenvalue `χ h`, for every `h`. Given an invariant positive definite form,
`integratedHeckeScalarControl` (module
`Langlands.Representation.Unitary.IntegratedHeckeScalarControl`) bounds the eigenvalue of
`ρ(h)` on `x` by the `L¹` norm of `h`, and shows that the eigenvalue of `ρ(star h)` on `x` is
the conjugate of that of `ρ(h)`; the measure `μ` is invariant under inversion
(`sphericalHaar_isInvInvariant`, module `Langlands.BaseChange.UnramifiedBaseChangeAdjoint`).
