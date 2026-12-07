# `κ`-lifts of discrete series are `κ`-elliptic

The module `Langlands.BaseChange.CyclicInductionKappaLiftEllipticStatement` defines the
proposition `CyclicInductionKappaLiftEllipticStatement.{u, v, uV, uW}`. It says that the
`κ`-twisted character of a `κ`-lift of a discrete series representation does not vanish on the
regular elliptic set. This is the first step of Henniart–Herb's proof of 5.3, Corollary 2. The
module states the proposition and does not prove it.

## The statement

The setting is that of `CyclicInductionDiscreteSeriesTemperedStatement`:

- `F : Type u` and `E : Type v` are nonarchimedean local fields given by instances. `F` has
  characteristic zero, and `E` is a finite extension of `F` with its module topology.
- `σ₀ : E ≃ₐ[F] E` generates a cyclic Galois group of order `d` (`IsCyclicAlgebra σ₀ d`), and
  `m > 0`.
- `κ : Fˣ →* Circle` is continuous, with kernel the norm group `LocalClassField.normSubgroup F E`.
- `b` is an `F`-basis of `E`, and `e₀ ≠ 0` satisfies `σ₀ e₀ = (-1)^(m(d-1)) e₀`. These define the
  embedding `GL_m(E) → GL_{md}(F)` and the transfer factor used by `IsKappaLift`.

Let `τ` be an irreducible square-integrable representation of `GL_m(E)` on `W : Type uW`
(`JacquetLanglands.IsSquareIntegrable`). Let `π` be an irreducible admissible representation of
`GL_{md}(F)` on `V : Type uV` with `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c`. The topological
instances of the two general linear groups are those of `LocalFieldTopology`, and
`GL_{md}(F)` carries its Borel σ-algebra. The conclusion holds for every Haar measure `μG` on
`GL_{md}(F)`: some Schwartz–Bruhat function `φ` on `GL_{md}(F)` has

- `IsEllipticSupported φ`: `φ` vanishes off the regular elliptic elements, those whose
  characteristic polynomial is separable and irreducible over `F` (`IsRegularElliptic`), and
- `twistedDistribution μG π hπ A φ ≠ 0`, that is `tr(π(φ) ∘ A) ≠ 0`.

All Haar measures are proportional, so the conclusion for one Haar measure implies it for all of
them.

## Relation to the source

Henniart–Herb (5.3, printed p. 152) call `π` `κ`-elliptic when its `κ`-twisted character
`Θ^κ_π` is nonzero on the set of elliptic elements of `G = GL_{md}(F)`. The proof of
Corollary 2 begins: "By formula (3.11) and Proposition 5.2, `π` is `κ`-elliptic". This module
states that sentence in distribution form.

- By 3.9 (printed pp. 142–144), `Θ^κ_π` is a locally constant function on the regular
  semisimple set `G′`. It vanishes at regular elements that are not conjugate to images of
  elements of `H = GL_m(E)`.
- Formula (3.11) (Proposition 3.11, printed pp. 144–146) computes `Θ^κ_π` at the images of
  `γ ∈ H ∩ G′`. For elliptic `γ` (Remark 2 after the Proposition, with Lemma 4.3), it equals a
  nonzero multiple of the sum of the values of `Θ_τ` at the Galois conjugates `σ(γ)`,
  `σ ∈ Gal(E/F)`. The multiple involves `c` and the transfer factor.
- Proposition 5.2 (printed p. 151) says that the restrictions of the characters `Θ_τ`, `τ`
  essentially square-integrable, to the elliptic elements of `H ∩ G′` are linearly
  independent. It is a consequence of the Jacquet–Langlands correspondence. Grouping the
  Galois conjugates of `τ` by isomorphism class shows that the sum in (3.11) is nonzero at some
  elliptic `γ ∈ H ∩ G′`.
- For `γ ∈ H ∩ G′`, being elliptic in `H` and in `G` is the same (3.10, printed p. 144). The
  characteristic polynomial of the image over `F` is the product of the Galois conjugates of the
  characteristic polynomial of `γ` over `E`. When it is separable it is the minimal polynomial
  over `F` of an eigenvalue of `γ`, so it is irreducible.

So `Θ^κ_π` is nonzero at some regular elliptic element of `G`. It is locally constant on `G′`,
and the regular elliptic elements form an open set. A function supported in a small
neighbourhood of that element therefore gives a nonzero value of the distribution.
The distribution form is the one used by `IsKappaLift`, which states the character identity of
Definition 3.7 for Schwartz–Bruhat functions. It also does not require the twisted character as
a function.

Henniart–Herb, 3.7, display the relation `A_π π(g) = κ(g) π(g) A_π`. `IsKappaIntertwiner`
uses the inverse relation: an operator satisfying the relation of 3.7 for `κ` satisfies that of
`IsKappaIntertwiner` for `κ⁻¹`. The twisted characters of an operator and of its inverse are
not proportional when `d ≥ 3`, since under conjugation by `x` they transform by `κ(det x)` and
`κ(det x)⁻¹` respectively. As the page of `KappaLift` explains, the covariance of 3.9, on which
(3.11) rests, goes with the direction of `IsKappaIntertwiner`. In any case the proposition
concerns the same operator `A` as the character identity of `IsKappaLift`, and the scalar
normalisation of `A` does not affect nonvanishing.

`CyclicInductionDiscreteSeriesTemperedEllipticReduction` uses the proposition, together with
`CyclicInductionKappaEllipticGenericTemperedStatement`, to prove
`CyclicInductionDiscreteSeriesTemperedStatement`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Source ID `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page =
  printed page − 130). Definition 3.7, printed p. 141; 3.9–3.10, printed pp. 142–144;
  Proposition 3.11, printed pp. 144–146;
  Proposition 5.2, printed p. 151; 5.3, Corollary 2 and its proof, printed p. 152.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
