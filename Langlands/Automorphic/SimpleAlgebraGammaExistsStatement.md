# Gamma factors of the irreducible admissible representations of a simple algebra

Module `Langlands.Automorphic.SimpleAlgebraGammaExistsStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`SimpleAlgebraGammaExistsStatement`, and contains no proof.

In words: let `F` be a finite extension of `ℚ_p` and `B` a central simple `F`-algebra. Every
irreducible admissible representation `π` of `Bˣ` has, for every nontrivial additive character
`ψ` of `F`, a nonzero local Godement–Jacquet gamma factor: a rational function of `q^(-s)` that
carries the zeta integrals of the coefficients of `π` to those of the contragredient. This is the
functional equation of Godement–Jacquet (1972), Theorem 3.3, for local fields of characteristic
`0`.

## Library notation

* `F : PadicField p` is a field `F.Carrier` with a finite-dimensional `Padic p`-algebra structure
  (module `Langlands.LocalField.Definitions`). `TF : F.TopologicalData` gives `F.Carrier` a
  topology that makes it a nonarchimedean local field, the module topology over `ℚ_p`.
  `TF.residueCardinality` is the cardinality `q` of the residue field and `TF.normalizedAbs` the
  normalized absolute value `|·|`, with `|x| = q^(-ord x)` for `x ≠ 0` and `|0| = 0` (module
  `Langlands.LocalField.Normalization.Definitions`, declarations on `PadicField.TopologicalData`).
* `B` has its module topology over `F` (`moduleTopology F.Carrier B`, Mathlib) and its Borel
  σ-algebra. The unit group `Bˣ` has Mathlib's topology of units, induced by
  `x ↦ (x, x⁻¹)`. With these topologies `Bˣ` is the group of `F`-points of the unit group of `B`,
  a locally compact totally disconnected group.
* `UnitaryAdditiveCharacter F.Carrier` is a continuous unitary additive character of `F`
  different from `1` (module `Langlands.HarmonicAnalysis.Basic`).
* `Langlands.IsAdmissible π` (module `Langlands.Representation.Smooth.Definitions`): every vector
  of `V` is fixed by some open subgroup of `Bˣ`, and for every open subgroup `K` the space of
  `K`-fixed vectors is finite-dimensional. `π.IsIrreducible` (Mathlib) says that the
  subrepresentations of `π` are exactly `0` and `V`, and `V ≠ 0`. No topology on `V` is used.
* `biSmoothMatrixCoefficients π` (module `Langlands.Representation.GodementJacquet.Zeta`) is the
  complex span of the functions `g ↦ ℓ(π(g) v)` on `Bˣ`, with `v` a smooth vector of `π` and `ℓ`
  a linear form on `V` fixed by `π` restricted to some open subgroup (a smooth vector of the dual
  representation).
* `IsSimpleGammaFactor q absF n ψ meas C gam` is defined in
  `Langlands.Automorphic.DivisionMemberGammaFactor`. It quantifies over every Schwartz–Bruhat
  function `Φ` on `B`, every `f ∈ C` and all rational functions `R`, `R'`, and has two hypotheses,
  both instances of `HasShiftedSimpleZetaValue`. The first says that the integral
  `Z(Φ, s + (n − 1)/2, f)` converges absolutely for all `s` in some right half-plane, and that
  for all `s` in some right half-plane `R` has no pole at `q^(-s)` and the integral equals
  `R(q^(-s))`. The second says the same of `Z(Φ̂, s + (n − 1)/2, f̌)` and `R'`. The integrals are
  formed with `meas` and `absF`, `Φ̂` is the Fourier transform of `Φ` for `ψ` and `meas`, and
  `f̌(x) = f(x⁻¹)`, with `f̌(x) = f(0)` for non-units `x` (`Ring.inverse`). The conclusion is
  `R'(q^(-(1 − s))) = gam(q^(-s)) R(q^(-s))` for every `s` such that `gam` and `R` have no pole at
  `q^(-s)` and `R'` has no pole at `q^(-(1 − s))`. The convergence hypotheses matter because the
  integral is a Bochner integral, which is `0` when the integrand is not integrable.

## The statement

`SimpleAlgebraGammaExistsStatement` is the following proposition. Let `p` be a prime,
`F : PadicField p` with `TF : F.TopologicalData`, and `n : ℕ`. Let `B : Type` be a
finite-dimensional `F`-algebra with `Algebra.IsCentral F B`, `IsSimpleRing B` and
`Module.finrank F B = n ^ 2`, with the topology and σ-algebra above. Let `ψ` be a unitary additive
character of `F` different from `1`, and `π : Representation ℂ Bˣ V` with
`Langlands.IsAdmissible π` and `π.IsIrreducible`. Let `C` be the set of functions `f : B → ℂ`
with `f x = 0` for every non-unit `x` and with `u ↦ f u` in `biSmoothMatrixCoefficients π`.
Then there are `gam : RatFunc ℂ` with `gam ≠ 0` and an additive Haar measure `meas` on `B` with

`IsSimpleGammaFactor TF.residueCardinality TF.normalizedAbs n ψ meas C gam`.

## Why the statement is true

`B ≅ M_m(D)` with `D` a central division algebra of degree `d` over `F` and `n = m d`. Since `F`
has characteristic `0`, `reducedTraceOf n` is the reduced trace `τ` of `B` and `simpleFourier` is
the Fourier transform (3.1) of Godement–Jacquet (page of `DivisionMemberGammaFactor`).

Since `π` is admissible, every vector is smooth, and the smooth vectors of the dual are the
contragredient `π̌`. So the functions `g ↦ ℓ(π(g) v)` are the coefficients of `π` in the sense
of Godement–Jacquet (printed p. 29), and `C` is their span, extended by `0` off `Bˣ`. Let
`meas` be the self-dual Haar measure of `B` for `ψ`. Theorem 3.3 (printed pp. 30–31) gives, for
every coefficient `f` and every `Φ`, the convergence of `Z(Φ, s + (n − 1)/2, f)` and
`Z(Φ̂, s + (n − 1)/2, f̌)` on a right half-plane, with rational continuations in `q^(-s)`, and
part (4), multiplied by `L(1 − s, π̌)`, gives

`Z(Φ̂, 1 − s + (n − 1)/2, f̌) = γ(s) Z(Φ, s + (n − 1)/2, f)`,
`γ(s) = (−1)^{m(d−1)} ε(s, π, ψ) L(1 − s, π̌) / L(s, π)`.

Here `ε(s, π, ψ)` is a nonzero constant times a power of `q^(-s)`, and `L(s, π)`, `L(s, π̌)`
are inverses of polynomials in `q^(-s)` with constant term `1`, so `γ(s) = gam(q^(-s))` for a
nonzero `gam : RatFunc ℂ`. Both zeta integrals are linear in the coefficient and converge on a
common right half-plane for finitely many coefficients, and a rational continuation is determined
by its values on a right half-plane. So the relation passes to the span `C`, and it holds for
any rational continuations `R`, `R'` as in `IsSimpleGammaFactor`.

## Comparison with the source

Godement–Jacquet state Theorem 3.3 for an irreducible admissible representation of the units of
a simple algebra over a local field; the statement restricts to finite extensions of `ℚ_p`.
Their coefficients are the functions `⟨π(g) v, ṽ⟩` with `ṽ` in the contragredient, which are the
generators of `biSmoothMatrixCoefficients π` for admissible `π`. The statement asks for one
gamma factor for the whole span of the coefficients and for some additive Haar measure: for the
measure `c` times the self-dual one the gamma factor is `c` times the gamma factor above (page of
`DivisionMemberGammaFactor`). The gamma factor includes the sign `(−1)^{m(d−1)}` of Theorem 3.3
(4). The rank condition `finrank F B = n²` fixes `n` as the degree of `B`; it is used in the shift
`(n − 1)/2`, in `reducedTraceOf n` and in `reducedNormPower`.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). §3, printed p. 29: the setting, the reduced trace, the Fourier transform (3.1) and
  coefficients. Theorem 3.3, printed pp. 30–31.
