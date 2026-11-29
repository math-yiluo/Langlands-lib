# Proof of the ℓ-adic/Weil unramified-twist orbit comparison

Module `Langlands.Correspondence.HenniartLadicWeilOrbitComparisonProof`. It imports
`Langlands.Correspondence.HenniartLadicWeilOrbitEquiv` and
`Langlands.Correspondence.HenniartLadicWeilTransportProof`, and proves the statement
`Langlands.Henniart.LadicWeilOrbitComparisonStatement` (module
`Langlands.Correspondence.HenniartLadicStatement`) as the theorem

```lean
theorem Langlands.Henniart.ladicWeilOrbitComparison :
    LadicWeilOrbitComparisonStatement.{uK, uΩ, uW}
```

with its three universe parameters free. The statement and its relation to Henniart (1988),
§§4.1–4.2, are explained in its own Markdown
([ℓ-adic statements](HenniartLadicStatement.md)). In short: for every nonarchimedean local
field `K` of either characteristic with separable closure `Ω`, every prime `ℓ` with
`((ℓ : ℕ) : 𝓀[K]) ≠ 0` and every ring homomorphism `ι : PadicAlgCl ℓ →+* ℂ`, there is an
equivalence `e` from `LadicUnramifiedOrbitClasses K Ω ℓ` to
`Weil.UnramifiedOrbitClasses (localDegree K Ω)` that sends the orbit of an irreducible ℓ-adic
class `ρ` of rank `k + 1` to the orbit of every irreducible Weil class `σ` of the same rank
whose underlying class is `ladicWeilTransport K Ω ℓ ι (ladicClassForget K Ω ℓ ρ)`, and with
`e '' ladicRefinedStratum K Ω ℓ ι k s f = weilRefinedStratum K Ω k s f` for all `k s f`.

The theorem uses no premise beyond those of the statement, and its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## The proof

The proof is the single term

```lean
ladicWeilOrbitComparison_of_transport ladicWeilTransport
```

combining two theorems of the Library at the same universes `uK uΩ uW`.

1. `Langlands.Henniart.ladicWeilTransport : LadicWeilTransportStatement.{uK, uΩ, uW}`
   (module `Langlands.Correspondence.HenniartLadicWeilTransportProof`): under the same
   hypotheses on `K`, `Ω`, `ℓ` and `ι`, the transport of every irreducible ℓ-adic class of
   rank `k + 1` (restriction along the projection of the local Weil group to the absolute
   Galois group, then extension of scalars along `ι`) is the underlying class of a
   continuous irreducible complex Weil class of rank `k + 1`
   ([transport proof](HenniartLadicWeilTransportProof.md)).
2. `Langlands.Henniart.ladicWeilOrbitComparison_of_transport :
   LadicWeilTransportStatement.{uK, uΩ, uW} → LadicWeilOrbitComparisonStatement.{uK, uΩ, uW}`
   (module `Langlands.Correspondence.HenniartLadicWeilOrbitEquiv`): given the transport
   statement, the equivalence is `Langlands.Henniart.LocalNumerical.ladicWeilOrbitEquiv`,
   its first condition is `ladicWeilOrbitEquiv_apply`, and its second condition is
   `ladicWeilOrbitEquiv_image_refinedStratum`
   ([orbit equivalence](HenniartLadicWeilOrbitEquiv.md)).

The orbit equivalence of the second theorem rests on the following results of the Library,
which together carry out Henniart's comparison of coefficients.

- **Twists.** `ladicWeilTwistParameter K Ω ℓ ι` sends an unramified ℓ-adic character `χ`
  to `ι` of its value at a geometric Frobenius lift; it is an injective group homomorphism
  into `ℂˣ`, and `ladicWeilTransport_unramifiedTwist` shows that the transport of the twist
  of a class by `χ` is the twist of its transport by the unramified Weil character with this
  parameter (module `Langlands.Correspondence.HenniartLadicWeilClassTwist`). Hence sending
  the orbit of `ρ` to the orbit of its transport is well defined.
- **Injectivity.** `exists_ladicUnramified_of_transport_twist` (same module): if the
  transports of two classes of the same rank differ by a complex unramified twist with
  parameter `z`, then `z` is the parameter of an unramified ℓ-adic character twisting one
  class into the other. Determinants at geometric Frobenius show that `z ^ n` is `ι` of a
  ratio of ℓ-adic determinants, which has norm one; algebraic closedness places `z` in the
  image of `ι`, and injectivity of the transport (`ladicWeilTransport_injective`, by
  equality of continuous characters on the dense image of the Weil group) identifies the
  classes.
- **Surjectivity.** `exists_unramifiedTwist_ladicWeilTransport` (module
  `Langlands.Correspondence.HenniartLadicFiniteImageModel`): every irreducible complex Weil
  class of rank `k + 1` has an unramified twist that is the transport of an irreducible
  ℓ-adic class of rank `k + 1`. By `weilGaloisTypeTwist` the twist is pulled back from a
  continuous irreducible complex Galois class; a continuous complex representation of the
  compact absolute Galois group has finite image, and `ladicModelOfContinuousComplex`
  gives a continuous ℓ-adic model defined over a finite extension of `ℚ_[ℓ]`
  (`exists_ladicWeilTransport_of_galoisPullback`).
- **Strata.** The Swan exponent of an ℓ-adic class is defined through its transport
  (`LadicHasSwan`), the transport keeps the rank, Weil Swan exponents and torsion numbers
  are invariant under unramified twists (`hasWeilSwan_weilUnramifiedTwist_iff`,
  `weilTorsionNumber_weilUnramifiedTwist`), and `ladicTorsionNumber_eq_weilTorsionNumber`
  shows that `ladicWeilTwistParameter` is a bijection from the stabilizer of `ρ` onto the
  stabilizer of its transport, so the torsion numbers agree. These give the equality of the
  images of the refined strata.

## Source

G. Henniart, *La conjecture de Langlands locale numérique pour GL(n)*, Ann. Sci. ENS (4) 21
(1988), 497–544 (`henniart-1988-numerical`, PDF SHA-256
`3de93884b6c4b26106d614e648cfb7f293f9f40a66ef352c0751e222a602f25c`), §4.1, pp. 509–510,
and §4.2, p. 510 (PDF pp. 14–15), where ℓ-adic representations of the Galois group are
compared with complex representations of the Weil group by restriction to the Weil group and
a change of coefficient field. The Lean proof follows that comparison through the Library
results listed above.
