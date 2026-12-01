# Gamma factors of the irreducible admissible representations of a non-split simple algebra

Module `Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsStatement`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It states one proposition,
`NonsplitSimpleAlgebraGammaExistsStatement`, and contains no proof.

In words: let `F` be a finite extension of `ℚ_p` and `B` a central simple `F`-algebra of degree
`n` that is not isomorphic to the matrix algebra `M_n(F)`. Every irreducible admissible
representation `π` of `Bˣ` has, for every nontrivial additive character `ψ` of `F`, a nonzero
local Godement–Jacquet gamma factor: a rational function of `q^(-s)` that carries the zeta
integrals of the coefficients of `π` to those of the contragredient. This is the case of
non-split `B` of the functional equation of Godement–Jacquet (1972), Theorem 3.3, for local
fields of characteristic `0`.

## Relation to `SimpleAlgebraGammaExistsStatement`

The proposition is `SimpleAlgebraGammaExistsStatement` (module
`Langlands.Automorphic.SimpleAlgebraGammaExistsStatement`) with one more hypothesis on `B`:

`IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`,

that is, there is no `F`-algebra isomorphism from `B` to the algebra of `n × n` matrices over
`F`. Every other hypothesis, the conclusion, and the order of the quantifiers are those of
`SimpleAlgebraGammaExistsStatement`. So `SimpleAlgebraGammaExistsStatement` holds as soon as
this proposition holds and the same conclusion holds for every `B` that admits an `F`-algebra
isomorphism `B ≃ₐ[F] M_n(F)` (the split case).

By Wedderburn's theorem `B ≅ M_m(D)` with `D` a central division algebra over `F` of dimension
`d²` and `n = m d`. If `d = 1` then `D = F` and `B ≅ M_n(F)`; so the hypothesis says exactly
that `d ≥ 2`.

## Library notation

The notation is that of `SimpleAlgebraGammaExistsStatement`; its page explains it in full.

* `F : PadicField p` is a finite extension of `ℚ_p` (module `Langlands.LocalField.Definitions`)
  and `TF : F.TopologicalData` gives it its local-field topology. `TF.residueCardinality` is the
  cardinality `q` of the residue field and `TF.normalizedAbs` the normalized absolute value
  (module `Langlands.LocalField.Normalization.Definitions`).
* `B` has its module topology over `F` (`moduleTopology F.Carrier B`) and its Borel σ-algebra;
  `Bˣ` has Mathlib's topology of units.
* `UnitaryAdditiveCharacter F.Carrier` is a continuous unitary additive character of `F`
  different from `1` (module `Langlands.HarmonicAnalysis.Basic`).
* `Langlands.IsAdmissible π` (module `Langlands.Representation.Smooth.Definitions`) says that
  every vector is fixed by an open subgroup of `Bˣ` and that the fixed vectors of each open
  subgroup form a finite-dimensional space; `π.IsIrreducible` is Mathlib's irreducibility.
* `biSmoothMatrixCoefficients π` (module `Langlands.Representation.GodementJacquet.Zeta`) is the
  complex span of the functions `g ↦ ℓ(π(g) v)` on `Bˣ`, with `v` a smooth vector of `π` and `ℓ`
  a smooth linear form on `V`.
* `IsSimpleGammaFactor q absF n ψ meas C gam` (module
  `Langlands.Automorphic.DivisionMemberGammaFactor`) says: for every Schwartz–Bruhat function `Φ`
  on `B`, every `f ∈ C` and all rational functions `R`, `R'` such that
  `Z(Φ, s + (n − 1)/2, f)` converges absolutely on a right half-plane and equals `R(q^(-s))` on a
  right half-plane, and `Z(Φ̂, s + (n − 1)/2, f̌)` does the same with `R'`, one has
  `R'(q^(-(1 − s))) = gam(q^(-s)) R(q^(-s))` wherever both sides are defined. The integrals are
  formed with `meas`, `absF` and the reduced norm, `Φ̂` is the Fourier transform for `ψ`, the
  reduced trace and `meas`, and `f̌(x) = f(x⁻¹)`.

## The statement

`NonsplitSimpleAlgebraGammaExistsStatement` is the following proposition. Let `p` be a prime,
`F : PadicField p` with `TF : F.TopologicalData`, and `n : ℕ`. Let `B : Type` be a
finite-dimensional `F`-algebra with `Algebra.IsCentral F B`, `IsSimpleRing B`,
`Module.finrank F B = n ^ 2` and no `F`-algebra isomorphism `B ≃ₐ[F] M_n(F)`, with the topology
and σ-algebra above. Let `ψ` be a unitary additive character of `F` different from `1`, and
`π : Representation ℂ Bˣ V` with `Langlands.IsAdmissible π` and `π.IsIrreducible`. Let `C` be
the set of functions `f : B → ℂ` with `f x = 0` for every non-unit `x` and with `u ↦ f u` in
`biSmoothMatrixCoefficients π`. Then there are `gam : RatFunc ℂ` with `gam ≠ 0` and an additive
Haar measure `meas` on `B` with

`IsSimpleGammaFactor TF.residueCardinality TF.normalizedAbs n ψ meas C gam`.

## Why the statement is true

Write `B = M_m(D)` with `D` a central division algebra of degree `d ≥ 2` over `F`, so that
`Bˣ = GL_m(D)`. Godement–Jacquet prove Theorem 3.3 (printed pp. 30–31) for every irreducible
admissible representation of `GL_m(D)`, as follows.

* §3 (printed pp. 31–48) reduces the theorem to absolutely cuspidal representations. Its main
  step is Theorem 3.4 (printed p. 36). There `σ'` and `σ''` are admissible representations of
  `GL_{m'}(D)` and `GL_{m''}(D)`, `m = m' + m''`, not assumed irreducible, on which `Fˣ` acts
  by scalars through quasicharacters `ω'` and `ω''`: `σ'(a) = ω'(a)·1` and `σ''(a) = ω''(a)·1`
  for `a ∈ Fˣ`. The theorem says: if the assertions of Theorem 3.3 hold for `σ'`, `σ''` and
  their contragredients, then they hold for the representation `π` of `GL_m(D)` induced from
  `σ' ⊗ σ''` on a maximal parabolic subgroup and for its contragredient. (Then `Fˣ` acts on `π`
  through `ω'ω''`.)
* §4 (printed pp. 48–56) proves the theorem when `m = 1`, that is, for the irreducible
  representations of `Dˣ`, which are finite-dimensional because `Dˣ` is compact modulo its
  centre (Proposition 4.4 and what follows it).
* §5 (printed pp. 56 ff.) proves it for the absolutely cuspidal representations of `GL_m(D)`
  with `m > 1`, whose coefficients are compactly supported modulo the centre
  (Proposition 5.1).

As explained on the page of `SimpleAlgebraGammaExistsStatement`, part (4) of Theorem 3.3,
multiplied by `L(1 − s, π̌)`, gives the functional equation
`Z(Φ̂, 1 − s + (n − 1)/2, f̌) = γ(s) Z(Φ, s + (n − 1)/2, f)` with
`γ(s) = (−1)^{m(d−1)} ε(s, π, ψ) L(1 − s, π̌) / L(s, π)` for the self-dual Haar measure of `B`,
and `γ(s) = gam(q^(-s))` for a nonzero `gam : RatFunc ℂ`. The relation passes to the span `C` of
the coefficients and to any rational continuations `R`, `R'`, which gives the proposition.

## Origin

The proposition is the part of `SimpleAlgebraGammaExistsStatement` that the Library's theory of
`GL_n(F)` does not reach. For `B ≅ M_n(F)` the group `Bˣ` is `GL_n(F)`, and the Library contains
a matrix form of the Godement–Jacquet functional equation for the irreducible representations
of Whittaker type of `GL_n(F)`
(`Langlands.GodementJacquet.GenericMatrixFunctionalEquationStatement`, module
`Langlands.Representation.GodementJacquet.GenericMatrixFunctionalEquationStatement`), whose
proof reduces to supercuspidal representations and to Tate's thesis. For
non-split `B` the proof needs the representation theory of `GL_m(D)` with `d ≥ 2` described
above. The hypotheses and the conclusion are copied from `SimpleAlgebraGammaExistsStatement`.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). §3, printed p. 29: the setting, the reduced trace, the Fourier transform (3.1) and
  coefficients. Theorem 3.3, printed pp. 30–31. Theorem 3.4, printed p. 36. §4 (division
  algebras), printed pp. 48–56. §5 (absolutely cuspidal representations), printed pp. 56 ff.
