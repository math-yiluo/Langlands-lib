# The operators `M(w, λ) : H_P → H_{P'}` on the imaginary axis (proof)

Lean module: `Langlands.Global.ImaginaryIntertwiningExistenceProof`, namespace
`Langlands.Global`.

This module proves `ImaginaryIntertwiningExistenceStatement` (module
`Langlands.Global.AdelicSpectralTransformInputs`) as the theorem
`imaginaryIntertwiningExistence`. The theorem has no hypotheses and no universe
parameters. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.
[Statement](AdelicSpectralTransformInputs.md)

## The statement

`ImaginaryIntertwiningExistenceStatement` is the existence of the operators
`M(w, λ) : H_P → H_{P'}` on the imaginary axis (Arthur 2005, Theorem 7.2(a);
Mœglin–Waldspurger IV.1.11 (b), VI.2.1 (i)). Take a connected reductive group `G` over a
number field `F` and two presented parabolics `P = MU` and `P' = M'U'` with Levi projections.
Take `K` maximal compact with `P(𝔸)K = P'(𝔸)K = G(𝔸)`, and Haar measures `μ_M`, `μ_{M'}`
compatible with the Iwasawa decompositions. Take coordinates `e`, `e'` on `X^*(P) ⊗ ℝ` and
`X^*(P') ⊗ ℝ` and continuous, nonnegative, compactly supported weights `β`, `β'` with
integral `1`; these define the Hilbert spaces `H_P` and `H_{P'}`
(`inducedHilbertSpace`). Let `(w, cw)` present an element of `W(P, P')` whose coordinate
change `x ↦ e'⁻¹(w(e x))` preserves Lebesgue measure. Then there is a family of continuous
complex-linear operators `Mop x : H_P → H_{P'}` with `IsImaginaryIntertwiningOperator`:
`Mop x` sends the class of `v ∈ A^2_P` to the class of the value at `λ = i e(x)` of every
admissible finite expansion `∑ q, coeff q λ • ψ q` of `M(w, λ) v`.

## The theorem `imaginaryIntertwiningExistence`

Its type is `ImaginaryIntertwiningExistenceStatement`.

Proof. The proof is a term. It applies the theorem `imaginaryIntertwiningExistenceBridge`
(module `Langlands.Global.AdelicImaginaryIntertwiningExistence`), which proves
`ImaginaryIntertwiningExistenceBridgeStatement`:

`IntertwiningImaginaryUnitarityStatement → InducedRestrictionMemLpStatement →
ImaginaryIntertwiningExistenceStatement`.

The term supplies the Library's proofs of the two premises:

1. `MainTermFamily.intertwiningImaginaryUnitarity` (module
   `Langlands.Global.LocalWavePacketMainTermFamilyProof`) proves
   `IntertwiningImaginaryUnitarityStatement`: holomorphy and unitarity of `M(w, λ)` on
   `A^2_P` for imaginary `λ`, in Gram-matrix form (Lapid 2011, p. 312;
   Mœglin–Waldspurger IV.1.11 (b), VI.2.1 (i)).
2. `inducedRestrictionMemLp` (module `Langlands.Global.AdelicInducedRestrictionMemLp`)
   proves `InducedRestrictionMemLpStatement`: the restriction `(k, m) ↦ φ(mk)` of every
   `φ ∈ A^2_P` is square integrable for the measure that defines `H_P` (Lapid 2011, §2,
   p. 311; Arthur 2005, §7).

In the bridge, for each `x`, the pairs of classes `([v], [∑ q, coeff q (i e(x)) • ψ q])`
coming from admissible expansions of `M(w, λ) v` have equal inner products, by the Gram
identity of the unitarity statement at `λ = i e(x)`. Square integrability of the
restrictions puts both entries of each pair in the Hilbert spaces. So the pairs lie in the
graph of a continuous linear operator `Mop x`, which is an isometry on the closure of the span
of their first entries and zero on its orthogonal complement. The Markdown of
`AdelicImaginaryIntertwiningExistence` describes this construction in full.

## Sources

- J. Arthur, *An introduction to the trace formula*, in: Harmonic Analysis, the Trace
  Formula, and Shimura Varieties, Clay Math. Proc. 4 (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, Theorem 7.2, printed p. 35
  (PDF page 47). Part (a): for `λ ∈ i𝔞_P^*`, `M(s, λ)` is analytic and extends to a unitary
  operator from `H_P` to `H_{P'}`. The Library statement asserts the existence of continuous
  linear operators with the intertwining property `IsImaginaryIntertwiningOperator`; it does
  not assert that they are unitary.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  in: On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9).
  §2, p. 311: the restrictions of elements of `A^2_P` and the inner product `(·,·)_P`;
  §2, p. 312: `M(w, λ)`, `λ ∈ i𝔞_P^*`, is unitary.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
  Tracts in Math. 113 (1995), registered as `moeglin-waldspurger-1995-spectral-decomposition`,
  IV.1.11 (b) (p. 141) and VI.2.1 (i) (p. 260): holomorphy and unitarity of `M(w, λ)` on the
  unitary axis.
