# Regular semisimple elements and invariant measures on regular conjugacy classes

Let `G` be a real Lie group modelled on `I : ModelWithCorners ℝ E H`. Its Lie algebra is
`GroupLieAlgebra I G`, the tangent space at `1`. Write `Ad(γ)` for
`groupTangentConjugation I γ`, the derivative at `1` of `x ↦ γ x γ⁻¹`. The module defines
the objects in Bouaziz (1994), Corollary 3.3.2(a), p. 582: "l'espace vectoriel engendré
par les mesures invariantes sur les orbites régulières est faiblement dense dans l'espace
des distributions invariantes". Bouaziz §1.1, p. 576, writes `G_reg` for the set of
regular semisimple elements of `G`.

## Regular semisimple elements

`adjointGeneralizedFixedDimension I γ` is the real dimension of the generalized eigenspace
of `Ad(γ)` for the eigenvalue `1` (Mathlib's `Module.End.maxGenEigenspace`).

`IsRegularSemisimple I γ` holds when two conditions hold. First, `Ad(γ)` is a semisimple
endomorphism (`Module.End.IsSemisimple`). Second, `adjointGeneralizedFixedDimension I γ` is
at most `adjointGeneralizedFixedDimension I x` for every `x : G`.

The definition is Harish-Chandra's. Suppose the Lie algebra is finite-dimensional. For
`x : G` let `m(x)` be the algebraic multiplicity of the eigenvalue `1` of `Ad(x)`, counted
as `0` if `1` is not an eigenvalue; it equals `adjointGeneralizedFixedDimension I x`. Let
`ℓ` be the least value of `m(x)` over `G`. Then
`det(t + 1 − Ad(x)) = t^{m(x)} ∏ (t + 1 − λ)`, the product over the eigenvalues `λ ≠ 1` of
`Ad(x)` (over `ℂ`, with multiplicity). Since `m(x) ≥ ℓ`, the polynomial is divisible by
`t^ℓ`. Its coefficient `D_G(x)` of `t^ℓ` is `0` when `m(x) > ℓ`, and it is
`∏ (1 − λ) ≠ 0` when `m(x) = ℓ`. Hence `D_G(x) ≠ 0` exactly when `m(x) = ℓ`. For example,
in `SL₂(ℝ)` every `Ad(x)` fixes a nonzero vector, so `ℓ = 1`, and `D_G(1) = 0`. For a
group of the Harish-Chandra class, `Ad(G)` lies in the group of inner automorphisms of the
complexified Lie algebra. Then `ℓ` is the rank of the Lie algebra, and the elements with
`D_G(x) ≠ 0` are semisimple. In that case the semisimplicity condition holds
automatically, and `IsRegularSemisimple` describes the set `G_reg`. The definition states
the semisimplicity explicitly, so that it does not depend on these facts.

## Invariant orbital measures

Let `G` carry a measurable structure. `IsInvariantOrbitalMeasure γ ν` says three things
about a measure `ν` on `G`:

- `ν` is finite on compact sets (`IsFiniteMeasureOnCompacts`);
- `ν` is invariant under every inner automorphism, `ν.map (x ↦ g x g⁻¹) = ν` for all `g`;
- the complement of the conjugacy class `{x γ x⁻¹ | x ∈ G}` has `ν`-measure zero.

The definition makes sense for any measurable structure on `G`, but it describes Bouaziz's
invariant measures on the orbit of `γ` only for the Borel structure. The statements that use
it impose `BorelSpace G` and a finite-dimensional model, with `G` Hausdorff and second
countable. In that setting, suppose the conjugacy class is closed and the orbit map
`G / Z_G(γ) → G` is a homeomorphism onto it, and suppose `G` and `Z_G(γ)` are unimodular.
The Borel sets of the closed class are the traces of Borel sets of `G`, so measures on the
class correspond to measures on `G` carried by it. Hence the measures `ν` above are the
nonnegative multiples of the pushforward of a `G`-invariant measure on `G / Z_G(γ)`. Then
`∫ f dν` is a multiple of the orbital integral `∫_{G/Z_G(γ)} f(x γ x⁻¹) dẋ`. This applies
in particular to regular semisimple `γ` in groups of the Harish-Chandra class. For other
measurable structures the comparison can fail. For example, give the discrete group `S₃`
the trivial σ-algebra. Then every nonempty set has outer measure equal to the total mass,
so no nonzero measure is carried by the class of a transposition. This file states the
definitions and does not prove these facts.

## Vanishing of regular orbital integrals

`HasVanishingRegularOrbitalIntegrals I f` says the following for a smooth compactly
supported test `f : ManifoldTestFunction I G`. For every `γ` with `IsRegularSemisimple I γ`
and every `ν` with `IsInvariantOrbitalMeasure γ ν`, the Bochner integral `∫ x, f x ∂ν` is
`0`. This is the vanishing of every element of the span of invariant measures on regular
orbits at `f`. Normalizing orbital integrals by `|D_G(γ)|^{1/2}`, or fixing Haar measures,
multiplies each of them by a nonzero constant. Such changes do not affect the condition.
