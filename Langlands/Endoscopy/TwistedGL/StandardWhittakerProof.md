# Proof of the Whittaker twist on the sorted standard module

The module `Langlands.Endoscopy.TwistedGL.StandardWhittakerProof` proves
`StandardWhittakerStatement`: on the normalized GL induction of irreducible
admissible tempered blocks with real, weakly decreasing parameters, every
twisted value `U` of the upper arrow of AGIKMS Theorem 3.4.2 is the operator
of the Whittaker twist, provided the twisted values at the parameter zero fix
a nonzero Whittaker functional (`WhittakerAtZero`). The source and the
conventions are on the page of the statement,
[StandardWhittakerStatement](StandardWhittakerStatement.md).

Throughout, $I_t$ is the representation of $\mathrm{GL}_n(F)$ on
`induced T D π t`, $N$ is the upper unipotent subgroup, $\chi$ is the
character `entrywiseCharacter ψ.complex n` and $\theta$ is `glTwist c n hc`,
the inverse transpose twisted by the field involution $c$.

## Normalization by one fixed functional

`isWhittakerOperator_of_fixes` treats a single parameter $t$ whose real
parts are weakly decreasing. Let $S$ be a linear automorphism of $I_t$ with
$S\,I_t(g) = I_t(\theta g)\,S$ that fixes some nonzero Whittaker functional
$\ell$. Then `IsWhittakerOperator θ I N χ S` holds: $S$ is an involution, a
Whittaker twist exists, and every Whittaker twist has operator $S$.

The proof applies `whittakerNormalization`, the Library's proof of
`WhittakerNormalizationStatement`, to $\theta$, $I_t$, $N$, $\chi$ and $S$.
Its hypotheses are met as follows.

- $\theta$ is involutive by `glTwist_involutive`.
- $\theta$ maps every element $u$ of $N$ to the element `upperTwist c hc n u`
  of $N$, and `entrywiseCharacter_upperTwist` shows that $\chi$ takes the same
  value there; this uses $\psi(c(x)) = \psi(x)$, which gives the same
  identity for the complex character `ψ.complex`.
- `TemperedInductionWhittakerStatement` supplies a nonzero Whittaker
  functional $\Omega$ on $I_t$ of which every Whittaker functional is a
  multiple.
- `standardEndomorphism`, the Library's proof of
  `StandardEndomorphismStatement`, shows that every self-intertwining
  operator of $I_t$ is a scalar, because the real parts of $t$ are weakly
  decreasing. A linear automorphism commuting with $I_t$ is in particular
  such an operator.

`whittakerNormalization` then gives a Whittaker twist $T$ for $\Omega$ whose
operator is involutive and equals the operator of every Whittaker twist for
every functional. The data $(S, \ell)$ form a Whittaker twist for $\ell$, so
$S$ is the operator of $T$. This gives all three clauses.

## Continuation from zero

`standardWhittaker_of` derives `StandardWhittakerStatement` from
`TemperedInductionWhittakerStatement`, `FlatTwistedValueStatement` and
`FlatWhittakerStatement`, and `standardWhittaker` applies it to their proofs
`temperedInductionWhittaker`, `flatTwistedValue` and `flatWhittaker`. Let $U$
be a twisted value at the sorted parameter $s$.

1. `FlatTwistedValueStatement` gives an operator $W$ of the compact model at
   zero that is a twisted value at zero, with `flatOperator W s = U`, such
   that for every complex $z$ the transported operator
   `flatOperator W (z • s)` is a twisted value at $z s$ and intertwines
   $I_{zs}$ with $I_{zs} \circ \theta$.
2. At $z = 0$ the transport is the identity: `extendParameterEquiv π 0 0`
   is the identity map by `extendParameterEquiv_refl_apply`, so
   `flatOperator W 0 = W`. Hence $W$ intertwines $I_0$ with
   $I_0 \circ \theta$. Since $W$ is a twisted value at zero,
   `WhittakerAtZero` gives a nonzero Whittaker functional on $I_0$ fixed by
   $W$. The parameter zero has constant real parts, so the first section
   applies at zero and shows that $W$ is involutive.
3. `TemperedInductionWhittakerStatement` holds at every complex parameter,
   so each $I_{zs}$ has a one-dimensional space of Whittaker functionals.
   With the involutivity of $W$, the twisted equivariance along the line and
   the fixed functional at zero, `FlatWhittakerStatement` shows that
   `flatOperator W (z • s)` fixes every Whittaker functional on $I_{zs}$. At
   $z = 1$ this says that $U$ fixes every Whittaker functional on $I_s$, and
   the case $z = 1$ of the first step says that $U$ intertwines $I_s$ with
   $I_s \circ \theta$.
4. A nonzero Whittaker functional on $I_s$ exists by
   `TemperedInductionWhittakerStatement`, and $U$ fixes it. The real parts of
   $s$ are weakly decreasing, so the first section applied at $s$ to $U$
   gives `IsWhittakerOperator`.

The hypotheses that the parameters are real and that the blocks are
admissible enter only through `FlatTwistedValueStatement`; the continuity of
$c$ and the self-dual measure enter only through the twisted values.

This follows the route sketched on the statement's page: the normalization
at zero, where the square of the twisted operator is a scalar endomorphism,
is carried to the sorted parameter in the compact model, and the scalar
endomorphisms with the Whittaker line at $s$ make the result independent of
the functional.
