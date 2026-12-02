# Zeta data of the absolutely cuspidal representations of a non-split simple algebra

Module `Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitAbsolutelyCuspidalZetaDataStatement`,
namespace `Langlands.GodementJacquet.SimpleAlgebra`. It states one proposition,
`NonsplitAbsolutelyCuspidalZetaDataStatement`, and contains no proof.

In words: let `F` be a finite extension of `ℚ_p` and `B` a central simple `F`-algebra of degree
`n` that is not isomorphic to `M_n(F)`. For every nontrivial additive character `ψ` of `F`, every
irreducible admissible absolutely cuspidal representation `π` of `Bˣ` has zeta data: its zeta
integrals converge on right half-planes, are rational functions of `q^(-s)`, and satisfy the
Godement–Jacquet functional equation with a nonzero gamma factor. This is the absolutely
cuspidal case of Theorem 3.3 of Godement–Jacquet (1972), proved in their §4 (`B` a division
algebra) and §5 (`B = M_m(D)` with `m > 1`), restricted to non-split `B`.

## Library notation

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
* `IsAbsolutelyCuspidal F π` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction`) says that for
  every idempotent `e ≠ 0, 1` of `B` the vectors `π(u) v − v`, `u ∈ 1 + e B (1 − e)`, span the
  whole space. This Jacquet-vanishing condition is imposed on arbitrary representations; for
  admissible irreducible `π` of the units of a central simple `B` it is Godement–Jacquet's
  definition (2.13): `V(P) = V` for every maximal proper parabolic subgroup `P`. The statement
  below assumes admissibility and irreducibility separately.
* `HasSimpleZetaData q absF n ψ π` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData`) says: there are a nonzero
  `gam : RatFunc ℂ` and an additive Haar measure `meas` on `B` such that for every
  Schwartz–Bruhat function `Φ` on `B` and every coefficient `f` of `π` extended by zero to `B`
  (`simpleCoefficients π`), the integrals `Z(Φ, s + (n − 1)/2, f)` and
  `Z(Φ̂, s + (n − 1)/2, f̌)` converge absolutely on a right half-plane, which may depend on `Φ`
  and `f`, and agree there with rational functions `R(q^(-s))` and `R'(q^(-s))`, and
  `R'(q^(-(1 − s))) = gam(q^(-s)) R(q^(-s))` wherever the three rational functions are defined.
  Here `Φ̂` is the Fourier transform for `ψ`, the reduced trace (`F` has characteristic `0`) and
  `meas`, and `f̌(x) = f(x⁻¹)`.

## The statement

`NonsplitAbsolutelyCuspidalZetaDataStatement` is the following proposition. Let `p` be a prime,
`F : PadicField p` with `TF : F.TopologicalData`, and `n : ℕ`. Let `B : Type` be a
finite-dimensional `F`-algebra with `Algebra.IsCentral F B`, `IsSimpleRing B`,
`Module.finrank F B = n ^ 2` and no `F`-algebra isomorphism `B ≃ₐ[F] M_n(F)`
(`IsEmpty (B ≃ₐ[F.Carrier] Matrix (Fin n) (Fin n) F.Carrier)`), with the topology and σ-algebra
above. Let `ψ` be a unitary additive character of `F` different from `1`, and
`π : Representation ℂ Bˣ V` with `Langlands.IsAdmissible π`, `π.IsIrreducible` and
`IsAbsolutelyCuspidal F π`. Then

`HasSimpleZetaData TF.residueCardinality TF.normalizedAbs n ψ π`.

By Wedderburn's theorem `B ≅ M_m(D)` with `D` a central division algebra of dimension `d²` over
`F` and `n = m d`. If `d = 1` then `D = F` and `B ≅ M_n(F)`; conversely, if `B ≅ M_n(F)` then
`d = 1` by the uniqueness of `D`. So the hypothesis on `B` says exactly that `d ≥ 2`.

## Why the statement is true

Godement–Jacquet prove Theorem 3.3 (printed pp. 30–31) for the absolutely cuspidal
representations of `GL_m(D)` in two steps.

* §4 (printed pp. 48–55) treats `m = 1`, `B = D` a division algebra. Then `B` has no idempotent
  other than `0` and `1`, so the condition `IsAbsolutelyCuspidal F π` is vacuous, and every
  admissible irreducible representation is absolutely cuspidal in Godement–Jacquet's sense
  (printed p. 27). Moreover `Dˣ` is compact modulo its centre, so the irreducible admissible
  representations are finite-dimensional.
  Proposition 4.4 (printed pp. 48–52) gives the convergence, the rationality and, in its part
  (3) (printed p. 49), an identity between operator-valued zeta integrals. Proposition 4.5
  (printed p. 52) uses that identity to construct an operator `γ(s)` relating `Z(Φ̂, n − s, π̌)`
  and `Z(Φ, s, π)`; since it commutes with `π`, it is a scalar, which gives the scalar
  functional equation (4.6) for every coefficient, with `γ(s)` a rational function of `q^(-s)`
  (printed p. 53). Proposition 4.7 (printed pp. 53–55) computes the factor `ε'` in the case of
  the trivial representation.
* §5 (printed pp. 56–72) treats `m > 1`. By Proposition 5.1 (printed p. 56) the coefficients of
  an absolutely cuspidal `π` are compactly supported modulo the centre, and the contragredient is
  absolutely cuspidal. Godement–Jacquet first normalize `π` by a twist `|ν|^t` so that its
  central character is unitary (printed pp. 61 and 67); for such `π` the unshifted zeta
  integrals converge for `Re s > 0` and are rational (printed p. 70). For a general absolutely
  cuspidal `π` the half-plane of convergence is shifted by the twist, so convergence holds on a
  sufficiently far right half-plane: for instance, if `π₀` has unitary central character and
  `t > 0`, then for `π = π₀ ⊗ |ν|^{−t}` the integral `Z(Φ, t, f)` diverges for a suitable
  coefficient `f` and a test function `Φ` equal to `1` near `0`. Proposition 5.10 (printed
  pp. 70–71) gives the functional equation `Z(Φ̂, n − s, f̌) = γ(s) Z(Φ, s, f)` with a monomial
  `γ(s)` in `q^(-s)`, which becomes the equation at `1 − s` after shifting both arguments by
  `(n − 1)/2`. Godement–Jacquet conclude "We have now completely established the Theorem
  (3.3)" on printed p. 72.

The page of the module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData`
explains how assertions (1), (2) and (4) of Theorem 3.3 give `HasSimpleZetaData`: one gamma
factor `γ(s) = gam(q^(-s))` serves all `Φ` and all coefficients, and the shifted integrals have
the rational continuations; the sign `(−1)^{m(d−1)}` of Theorem 3.3 (4) is part of the gamma
factor. Godement–Jacquet's §§4–5 hold for every central division algebra `D`, including
`D = F`; the proposition restricts to `d ≥ 2`, the case of the non-split algebras.

## Origin

Godement–Jacquet reduce Theorem 3.3 to absolutely cuspidal representations (§3, printed
pp. 31–47): every irreducible admissible representation that is not absolutely cuspidal is a
subrepresentation of a representation induced from a maximal parabolic subgroup
(Proposition 2.12), and the assertions of Theorem 3.3 pass to induced representations
(Theorem 3.4). The proposition is the base case of that reduction for non-split algebras: the
corners `e B e` of a non-split `B` are again non-split (`e B e ≅ M_{m'}(D)`), so the reduction
stays inside the class of non-split algebras. The hypotheses on `F`, `B`, `ψ` and `π` other
than absolute cuspidality are those of Theorem 3.3 for a non-split algebra over a `p`-adic
field, and the conclusion is the predicate `HasSimpleZetaData`, which records the convergence
and the rational continuations that the reduction passes through induction.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). Definition (2.13), printed p. 26; the rank-zero case, printed p. 27. Theorem 3.3,
  printed pp. 30–31. §4 (division
  algebras), printed pp. 48–55: Proposition 4.4 (pp. 48–52, part (3) on p. 49), Proposition 4.5
  (p. 52), the scalar functional equation (4.6) (p. 53), Proposition 4.7 (pp. 53–55). §5
  (absolutely cuspidal representations),
  printed pp. 56–72, Proposition 5.1 (p. 56), the unitary central character normalization
  (pp. 61, 67), convergence (p. 70), Proposition 5.10 (pp. 70–71).
