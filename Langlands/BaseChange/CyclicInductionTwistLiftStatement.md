# `κ`-lifts and twists by characters

`Langlands.BaseChange.CyclicInductionTwistLiftStatement` states
Proposition 4.5 (b) of Henniart–Herb: the `κ`-lift of a twist of `τ` by a
character of `F^×` composed with the norm is the corresponding twist of the
`κ`-lift of `τ`.

## The statement

Let `F` and `E` be nonarchimedean local fields, with `E` a finite extension
of `F` carrying its `F`-module topology. Fix an `F`-automorphism `σ₀` of `E`,
natural numbers `d` and `m`, a character `κ : Fˣ →* Circle`, an `F`-basis `b`
of `E` indexed by `Fin d` and an element `e₀` of `E`. These are the data of
`IsKappaLift` (`Langlands/BaseChange/KappaLift.lean`): `b` gives the
embedding `GL_m(E) → GL_{md}(F)`, and `κ`, `σ₀` and `e₀` give the transfer
factor.

Let `τ` be an admissible representation of `GL_m(E)` and `π` an admissible
representation of `GL_{md}(F)`, on complex vector spaces in independent
universes, `A` a linear endomorphism of the space of `π` and `c ∈ ℂ`. Let
`χ : Fˣ →* ℂˣ` be a character whose complex values depend continuously on
the argument. Put

```text
τχ = twist ((χ ∘ N_{E/F}) ∘ det) τ,
πχ = twist (χ ∘ det) π,
```

with `N_{E/F}` the norm on units, `LocalClassField.normUnits F E`. For all
admissibility proofs of `τχ` and `πχ`, the statement asserts:

```text
IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c  →  IsKappaLift b κ σ₀ e₀ τχ hτχ πχ hπχ A c.
```

The operator `A` and the constant `c` do not change. The admissibility
hypotheses are part of `IsKappaLift`; for continuous `χ` they follow from
those of `τ` and `π`.

## Relation to the source

Henniart–Herb state 4.5 (b) for an irreducible `τ` with `κ`-lift `π` and a
character `χ` of `F^×`: `(χ ∘ N_{E/F}) τ` lifts to `χ π`. Their proof is one
line: for `γ ∈ H ⊂ G'` one has `det_G(γ) = N_{E/F}(det_H(γ))`. The
statement here is the distributional form, for admissible representations,
with the operator and the constant of the lift kept: the twisted trace of
`χ π` against `A` at a test function `φ` is the twisted trace of `π` at
`φ · (χ ∘ det)`, the trace of `(χ ∘ N_{E/F}) τ` at `f` is the trace of `τ`
at `f · (χ ∘ N_{E/F} ∘ det)`, and the weighted test functions still match
because both weights are constant on conjugacy classes and agree at
corresponding elements. The intertwining relation of `A` with `χ π` is
that with `π`, since the twist multiplies `π(g)` and `π(g) A` by the same
scalar.

No hypothesis is made on `κ`, `σ₀`, `e₀`, `b` or `d`: the argument does
not use them. In particular `E/F` need not be cyclic, and `F` need not have
characteristic zero.

For `χ = |·|_F^s` with `s` real, the twist `χ ∘ N_{E/F}` is `|·|_E^s`, since
`|N_{E/F}(x)|_F = |x|_E` for the normalized absolute values
(`TwistedLocalDescent.residueNormalizedAbsoluteValue_norm`). So the
statement contains the case of the twists `τ ⊗ ν^s` and `π ⊗ ν^s`, in the
Library's notation `realPowerTwist (determinantNorm E m) s τ` and
`realPowerTwist (determinantNorm F (m * d)) s π`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
`henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
Proposition 4.5 (b) and its proof, printed p. 149; the definition of a
`κ`-lift in §3.7, printed p. 141 (PDF p. 11).
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
