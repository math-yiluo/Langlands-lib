# Index functions from their traces

Module `Langlands.Representation.RealReductive.IndexFunctionReductionStatement`, statement
`Langlands.RealReductive.IndexFunctionReductionStatement`. Nothing is proved here.

The orbital integrals of an index function follow from its traces. This statement records
that implication: the trace of the index measure, the existence of functions with the index
traces, and the orbital integrals of functions with the traces of a central measure on `K`
give `IndexFunctionStatement`.

## Statement

For a linear real reductive group `R`, `IndexFunctionReductionStatement R` is the
implication: if

- `IndexMeasureTraceStatement R` (the measure `φ_E dk` has trace `I(V; E)` on every
  admissible `V`),
- `IndexFunctionExistenceStatement R` (clause (i) of `IndexFunctionStatement`),
- `RegularizedMeasureOrbitalStatement R` (the orbital integrals of a function with the
  traces of `φ dk`, for a continuous, `K`-finite class function `φ` on `K`), and
- `G` has an elliptic regular element (`∃ γ, R.IsEllipticRegular γ`) as soon as
  `R.harishChandraPair` has a Hermitian grading,

then `IndexFunctionStatement R`. The four universe levels of `IndexFunctionStatement`
(those of `𝔸`, of `G`, of the Hilbert spaces and of `E`) are the same in the hypotheses.

## Scope

The hypotheses on `G` (`R.IsConnectedRealPoints`, `ConnectedSpace G`, `R.zeroGroup = ⊤`)
are inside the statements `IndexFunctionExistenceStatement`,
`RegularizedMeasureOrbitalStatement` and `IndexFunctionStatement`, the same in all three.
`IndexMeasureTraceStatement` makes no hypothesis on `G` and holds in the wider setting of
every linear real reductive group. The elliptic regular element is
a hypothesis because `RegularizedMeasureOrbitalStatement` assumes one while
`IndexFunctionStatement` does not. A Hermitian grading does give one, as follows. The
grading element `H` is central in `𝔨_ℂ` and `ker ad H = 𝔨_ℂ`, so a Cartan subalgebra of
`𝔨_ℂ` contains `H`, has its centralizer in `𝔨_ℂ`, and is a Cartan subalgebra of `𝔤_ℂ`.
The regular elements of the corresponding compact torus of `K` are elliptic regular. The
reduction does not carry out this argument: it takes the existence of an elliptic regular
element under a Hermitian grading as an explicit premise. The Library has the objects the
argument works with: the predicate `IsCompactCartan` (module
`Langlands.Representation.RealReductive.CompactCartan`), the function `weylDiscriminant`
(module `Langlands.Representation.RealReductive.Regular`), and the theorem
`exists_isRegular_mem_cartanSubgroup_connectedComponent` (module
`Langlands.Representation.RealReductive.CartanRegularCurve`), which gives regular elements
in a Cartan subgroup.

## Sources

- L. Clozel, J.-P. Labesse, *Orbital integrals and distributions*, in *On certain
  L-functions*, Clay Math. Proc. 13 (2011), 107–115. Theorem 2.2, p. 109, computes the
  orbital integrals of a compactly supported measure `φ dk` on `K`, for a central `φ`.
  Lemma 3.2 and Proposition 3.3, pp. 111–112, pass to smooth functions with the traces of
  such a measure; the derived statement `RegularizedMeasureOrbitalStatement` carries out
  this passage for a general `φ`, and the reduction uses it. Source ID
  `clozel-labesse-2011-orbital-integrals-distributions`.
- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616, §2, p. 609 and Proposition 5, p. 611: the index measure and the index function.
  Source ID `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
- The reduction and its route are item S10.5‴ (X5) of the design note
  `notes/representation/real-reductive-groups-design.md`.

## Derivation

Assume the four hypotheses and the hypotheses of `IndexFunctionStatement`: `Hg`,
`(E, σ_K, σ)` with `R.IsKTypeDifferential σK σ`, a Haar measure `μ` and a neighbourhood
`W` of `K`. Let `φ_E = R.indexDensity Hg σK`.

1. `IndexFunctionExistenceStatement` gives `f`, smooth, compactly supported,
   bi-`K`-finite, with `tsupport f ⊆ W` and clause (i) of `IndexFunctionStatement`.
2. By `IndexDensityStatement` (b)–(d), `φ_E` is continuous, a class function and
   `K`-finite on `K`; the matrix coefficients of `σ_K` are continuous by
   `R.IsKTypeDifferential σK σ`. By `IndexMeasureTraceStatement`, `φ_E dk` has trace
   `I(V; E)` on every admissible `V`, and by step 1 so has `f` when `V` has finite length.
   So the trace hypothesis of `RegularizedMeasureOrbitalStatement` holds with
   `c = I(V; E)`. The fourth hypothesis, applied to `⟨Hg⟩ : Nonempty (HermitianGrading
   R.harishChandraPair)`, gives an elliptic regular element, which
   `RegularizedMeasureOrbitalStatement` assumes.
3. `RegularizedMeasureOrbitalStatement` gives clause (ii) of `IndexFunctionStatement`, and
   at an elliptic regular `k ∈ K`, for orbital measure data with centralizer mass `m`,
   `m · det_ℝ(1 − Ad(k) | 𝔭) · O_k(f) = φ_E(k)`. (The statement writes this determinant
   on `𝔤` as that of `1 − Ad(k) ∘ pr_𝔭`, which is block triangular for `𝔤 = 𝔨₀ ⊕ 𝔭` with
   blocks `1` and `1 − Ad(k)|_𝔭`.)
4. The real determinant on `𝔭` is the complex determinant on `𝔭_ℂ = 𝔭⁺ ⊕ 𝔭⁻`, and both
   summands are `Ad(k)`-stable, so
   `det_ℝ(1 − Ad(k) | 𝔭) = det(1 − Ad(k) | 𝔭⁺) · det(1 − Ad(k) | 𝔭⁻)`.
5. Write `H = A + iB` with `A, B` in the centre of `𝔨₀`. On `𝔭_ℂ`, `ad A` and `ad B`
   commute and have imaginary eigenvalues, while `ad H` has eigenvalues `±1`; so
   `ad A = 0` on `𝔭_ℂ`, and the conjugation of `𝔤_ℂ` along `𝔤` maps `H` to an element
   acting as `−ad H` on `𝔭_ℂ`. This conjugation commutes with `Ad(k)` and exchanges `𝔭⁺`
   and `𝔭⁻`. So the eigenvalues of `Ad(k)` on `𝔭⁻` are the conjugates `z̄_j` of its
   eigenvalues `z_j` on `𝔭⁺`, all of modulus one, and
   `det(1 − Ad(k⁻¹) | 𝔭⁻) = ∏_j (1 − z_j) = det(1 − Ad(k) | 𝔭⁺)`.
6. By `IndexDensityStatement` (a), `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k) | 𝔭⁺)`. With
   steps 3 and 4,
   `m · det(1 − Ad(k) | 𝔭⁺) · det(1 − Ad(k) | 𝔭⁻) · O_k(f) =
   tr σ_K(k⁻¹) · det(1 − Ad(k) | 𝔭⁺)`.
7. `det(1 − Ad(k) | 𝔭⁺) ≠ 0`: a nonzero `X ∈ 𝔭` fixed by `Ad(k)` would put the
   non-compact one-parameter group `exp(tX)` in the centralizer of `k` in `⁰G = G`, which
   is compact for elliptic regular `k`. Cancelling gives clause (iii):
   `m · det(1 − Ad(k) | 𝔭⁻) · O_k(f) = tr σ_K(k⁻¹)`.

The proof thus also uses `IndexDensityStatement`, which is not among the hypotheses, and
the fact that `Hg.minusAd` is the restriction of `Ad` to `𝔭⁻`.

## Use

With proofs of its four hypotheses, the reduction gives `IndexFunctionStatement`. One
application is to the Harris group: the Lean declaration
`HarrisKottwitzIndexRealTestsStatement` (module
`Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests`) is a Prop-valued existence statement
for Kottwitz's real test functions with their stable orbital values at semisimple elements,
and the construction proposed in its accompanying Markdown takes an index function as
input. `IndexFunctionStatement` supplies such an input: the index traces, the vanishing of
the ordinary orbital integrals at the regular elements that are not elliptic regular, and their
explicit value at the elliptic regular elements of `K`. The Harris construction further
needs stable sums of orbital integrals and their extension to all semisimple elements,
which are not part of `IndexFunctionStatement`.
