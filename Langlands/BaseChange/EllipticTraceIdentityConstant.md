# The nonzero elliptic trace constant and its independence of Haar measure

Module `Langlands.BaseChange.EllipticTraceIdentityConstant`, namespace `Langlands.BaseChange`.
It defines the test pairs of the elliptic twisted trace identity and proves that a trace
relation on these pairs for one pair of Haar measures gives the identity for every pair of
Haar measures with one nonzero constant.

## Test pairs

Let `F` be a topological field, `E` a commutative topological `F`-algebra, `σ` an `F`-algebra
automorphism of `E`, and `l`, `n` natural numbers. The groups `GL_n(F)` and `GL_n(E)` carry
Borel measurable structures. For measures `μF` on `GL_n(F)` and `μE` on `GL_n(E)` and
functions `φ : GL_n(E) → ℂ`, `f : GL_n(F) → ℂ`, the proposition
`IsEllipticNormTestPair σ l μF μE φ f` is the conjunction of

* `IsSigmaEllipticSupported σ l φ`: `φ` is supported in the σ-elliptic set;
* `IsEllipticSupported f`: `f` is supported in the regular elliptic set;
* `det g` lies in the image of the norm `Eˣ → Fˣ` whenever `f g ≠ 0`;
* `AreConcordant σ l μF μE φ f`: `φ` and `f` are concordant for the two measures.

These are the four conditions on a test pair in `HasEllipticTraceIdentity`.

`IsEllipticNormTestPair.of_smul_measures`: for nonzero `s, t : ℝ≥0`, a test pair `(φ, f)`
for the measures `s • μF`, `t • μE` gives the test pair `(t • φ, s • f)` for `μF`, `μE`.
The support conditions are unchanged by nonzero scalars, and concordance is transported by
`areConcordant_of_smul_measures` of `Langlands.BaseChange.TraceDistributionHaarScaling`.

## Results

From here `F` is a nonarchimedean local field of characteristic zero and `E` has the module
topology over `F`; `σ` satisfies `IsCyclicAlgebra σ l`.

`exists_isEllipticNormTestPair`: for Haar measures `μF`, `μE`, every Schwartz–Bruhat function
`φ` on `GL_n(E)` supported in the σ-elliptic set is the twisted member of a test pair
`(φ, f)` with `f` Schwartz–Bruhat. The proof takes the regular elliptic function supplied by
`ellipticTransfer` and multiplies it by the indicator of the matrices whose determinant is
a norm. The norm image is clopen (`isClopen_normUnitsRange`). For a norm-associated pair
the determinant of the ordinary element is a norm (`IsNormAssociated.norm_determinant_units_eq`),
so `ConcordanceLocalization.concordant_cutoff_ordinary` shows that the cutoff is still
concordant with `φ`.

`exists_ellipticTraceConstant`: let `GL_n(F)` and `GL_n(E)` be Hausdorff, locally compact and
totally disconnected, `π` and `τ` admissible complex representations of `GL_n(F)` and
`GL_n(E)`, and `A` a linear endomorphism of the space of `τ`. Suppose that for Haar measures
`μF₀`, `μE₀` and complex numbers `a`, `b` with `b ≠ 0`,

`b · tr(τ(φ) ∘ A) = a · tr π(f)`

for all Schwartz–Bruhat test pairs `(φ, f)` for `μF₀`, `μE₀`, the traces being
`twistedDistribution μE₀ τ _ A φ` and `Character.distribution μF₀ π _ f`, and that some
Schwartz–Bruhat `φ` supported in the σ-elliptic set has `tr(τ(φ) ∘ A) ≠ 0` for `μE₀`.
Then there is `c ≠ 0` such that for all Haar measures `μF`, `μE` and all Schwartz–Bruhat
test pairs `(φ, f)` for them, `tr(τ(φ) ∘ A) = c · tr π(f)` with the traces taken for `μE`
and `μF`.

Proof. Take `c = a / b`. If `a = 0`, complete the function `φ` with nonzero twisted trace
to a test pair by `exists_isEllipticNormTestPair`; the relation gives `b · tr(τ(φ) ∘ A) = 0`,
which is impossible. For other Haar measures write `μF = s • μF₀` and `μE = t • μE₀` with
`s, t ≠ 0` (`exists_eq_smul_of_isHaarMeasure`). A test pair `(φ, f)` for `μF`, `μE` gives
the test pair `(t • φ, s • f)` for `μF₀`, `μE₀`. The relation for this pair and the
scaling formulas `twistedDistribution_smul_measure`, `distribution_smul_measure` give the
identity.

`HasEllipticTraceIdentity.of_fixedHaar`: with the same hypotheses and `A` a
`SigmaIntertwiner σ n τ`, the proposition `HasEllipticTraceIdentity σ l π hπ τ` holds, with
intertwiner `A` and the constant of `exists_ellipticTraceConstant`.
