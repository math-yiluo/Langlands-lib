# The identity σ-lift for an algebra isomorphic to the base field

Module `Langlands.BaseChange.DegreeOneAlgebraSigmaLift`, namespace `Langlands.BaseChange`.

## Statement

`isSigmaLift_of_ringEquiv_of_characterLocalIntegrability` assumes
`CharacterLocalIntegrabilityStatement.{u, uV}`. Its data are:

- a nonarchimedean local field `F : Type u` of characteristic zero;
- a commutative topological `F`-algebra `E` with continuous structure map, whose group
  `GL_n(E)` is Hausdorff, locally compact and totally disconnected;
- a ring isomorphism `κ : E ≃+* F` that is a homeomorphism and fixes `F`, that is
  `κ (algebraMap F E a) = a`;
- an `F`-algebra automorphism `τ` of `E` that is the identity, `τ x = x` for all `x`;
- an irreducible admissible representation `π` of `GL_n(F)` on a space in `Type uV`;
- an admissible representation `ρ` of `GL_n(E)` on a space in an arbitrary universe, with an
  equivalence of `ρ` with `π ∘ κ`. Here `π ∘ κ` is `π` composed with the entrywise isomorphism
  `generalLinearRingEquiv κ : GL_n(E) ≃ GL_n(F)`.

The conclusion is that there is a σ-intertwiner `A` with `IsSigmaLift τ 1 π ρ A 1`. So `ρ` is a
σ-lift of `π` for the automorphism `τ` and the degree `1`, with constant `1`: for all Haar
measures `μF` on `GL_n(F)` and `μE` on `GL_n(E)` and all Schwartz–Bruhat functions `φ` on
`GL_n(E)` and `f` on `GL_n(F)` that are concordant (`AreConcordant τ 1 μF μE φ f`), the twisted
trace of `ρ` at `φ` with `A` equals the trace of `π` at `f`. The intertwiner is the identity
map.

## Proof

Since `τ` is the identity, it is rewritten as `1`, and the identity map of the space of `ρ` is
a σ-intertwiner. With this intertwiner the twisted distribution of `ρ` is its ordinary
character distribution (`twistedDistribution_one`). The given equivalence identifies it with
the distribution of `π ∘ κ` (`Character.distribution_eq_of_equiv`). The change of variables
along `κ` (`distribution_comp_equiv`) turns that into the character distribution of `π`, for
the pushforward measure `κ_* μE` (a Haar measure on `GL_n(F)`), evaluated at `φ ∘ κ⁻¹`.

Concordance moves along `κ` by `concordanceRingEquiv`. That theorem is applied to the
coefficient isomorphisms `F → F` (the identity) and `κ⁻¹ : F → E`, with the identity
automorphisms on both sides. The measure conditions use the pushforward of `μF` along the
identity, which is `μF`, and the pushforward of `κ_* μE` along `κ⁻¹`, which is `μE`. The
result is that `(φ ∘ κ⁻¹, f)` is concordant for the trivial extension `F/F`, with the measures
`μF` and `κ_* μE`.

`isSigmaLift_self_of_characterLocalIntegrability` (module
`Langlands.BaseChange.DegreeOneSigmaLiftFromCharacter`) is the case `E = F`. It gives the
identity σ-lift of `π` to itself with constant one on such pairs. So the character distribution
of `π` for `κ_* μE` at `φ ∘ κ⁻¹` equals its character distribution for `μF` at `f`, which is the
claim.

## Ordinary characters from twisted characters

`isSigmaRegular_one_iff_isRegularSemisimple` says that, for the identity automorphism of `F` and
degree one, an element of `GL_n(F)` is σ-regular exactly when it is regular semisimple. For
these data the norm of `δ` is `δ`, and `baseChange F F n` is the identity. So `δ` is
norm-associated with `γ` exactly when it is conjugate to `γ`, and regular semisimplicity is
invariant under conjugation (`isRegularSemisimple_conj_iff`).

The theorem `characterLocalIntegrability_of_twisted` in `SigmaLiftCharacterIdentity.Reduction` derives `CharacterLocalIntegrabilityStatement.{u, uV}`
from `TwistedCharacterLocalIntegrabilityStatement.{u, u, uV}`. The twisted statement is applied
to the trivial cyclic algebra `F/F` (`isCyclicAlgebra_one`), the identity automorphism and the
identity intertwiner. For the identity twist a twisted character function is a character
function (`isTwistedCharacterFunction_one_iff`). Its local constancy at σ-regular elements is
local constancy at regular semisimple elements, since every regular semisimple element is σ-regular for the identity twist.

## Role

At a finite place `v` of a number field `K` with a single place `w` above it in an extension
`L/K` of degree one, the algebra `K_v ⊗_K L` is isomorphic to `K_v`. The module
`Langlands.TraceFormula.CuspidalCyclicLiftDegreeOne` applies this theorem there, with `κ` the
composite of `tensorUniqueCompletion` and the inverse of the completed transport
`finiteCompletionEquiv`. The notion of σ-lift is that of Henniart–Lemaire (2011), II.2.7,
printed p. 67, as defined by `IsSigmaLift`.
