# Local trace identities on test functions with norm determinants

The module `Langlands.BaseChange.RegularNormTraceIdentity` proves two results
about concordant test functions for a local cyclic algebra. The transfer step
uses the direction of Henniart–Lemaire, *Changement de base et induction
automorphe pour GL_n en caractéristique non nulle*, I.2.5, Proposition (1),
printed p. 18, from a σ-regularly supported test to an ordinary one. The norm
cutoff restricts the ordinary support. The trace-sum argument gives the local
calculation used after (6.5) in Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula*, Chapter 1, §6.3(b), printed p. 57.

## Test pairs with regular support and norm determinants

Let `K` be a nonarchimedean local field of characteristic zero and `A` a
commutative `K`-algebra with the module topology. The automorphism `σ` satisfies
`IsCyclicAlgebra σ l`. For any Haar measures on `GL_n(K)` and `GL_n(A)`,
`exists_regular_norm_concordant` gives a concordant partner `f` for each
σ-regularly supported Schwartz–Bruhat function `φ`. The partner `f` has regular
support and `det g ∈ N(A^×)` whenever `f g ≠ 0`.

`regularTransfer` gives a regularly supported `f'` concordant with `φ`.
The norm image is clopen by `isClopen_normUnitsRange` since the dimension
`l` is positive. The proof cuts `f'` to the clopen set of matrices whose
determinants are norms. Determinants are conjugation invariant, and the
determinant of each class associated with a twisted class is a norm by
`IsNormAssociated.norm_determinant_units_eq`. These facts allow
`ConcordanceLocalization.concordant_cutoff_ordinary` to preserve concordance.
The support of the cutoff lies in that of `f'` and retains regular support.

## The constant of the trace identity

`exists_traceIdentity_const` works in the same setting, with the general
linear groups Hausdorff, locally compact, totally disconnected and second
countable. Take an admissible representation `τ` of `GL_n(A)` with an
endomorphism `B` of its space, and a finite family `π_i` (`i : Fin k`) of
admissible representations of `GL_n(K)` with coefficients `a i`. Take Haar
measures `μF₀`, `μE₀` and assume the following.

1. `tr (τ(φ) ∘ B) = Σ_i a i · tr π_i(f)` for the measures `μF₀`, `μE₀`. This
   is assumed for all concordant pairs `(φ, f)` with `φ` σ-regularly
   supported, `f` regularly supported, and `det g` a norm wherever `f g ≠ 0`.
2. For all `i`, `j` and every Haar measure, `tr π_i(f) = tr π_j(f)` for every
   `f` with norm determinants on its support.
3. `tr (τ(φ₀) ∘ B) ≠ 0` for some σ-regularly supported `φ₀`, for the measure
   `μE₀`.

The theorem gives `i₀` and `c ≠ 0` such that `tr (τ(φ) ∘ B) = c · tr π_{i₀}(f)`
for every Haar pair and all concordant tests with the supports in hypothesis 1.

The proof writes `μF = s • μF₀` and `μE = t • μE₀` with `s`, `t` nonzero by
`exists_eq_smul_of_isHaarMeasure`. For a pair `(φ, f)` concordant for `μF`, `μE`,
`areConcordant_of_smul_measures` gives concordance of `(t • φ, s • f)` for
`μF₀`, `μE₀`. The rescaling preserves the support conditions. The linearity of the
two distributions and `twistedDistribution_smul_measure` and `distribution_smul_measure`
turn hypothesis 1 for the rescaled pair into the identity for `μF`, `μE`.
[TraceDistributionHaarScaling](TraceDistributionHaarScaling.md)

`exists_regular_norm_concordant` gives a test `f₀` concordant with `φ₀`.
The identity on `(φ₀, f₀)` shows that the family is nonempty, since an empty
sum would force the twisted trace to vanish. The proof chooses `i₀ = 0`.
Hypothesis 2 makes each ordinary trace equal to `tr π_{i₀}(f)`, so the sum
is `(Σ_i a i) · tr π_{i₀}(f)`. The scalar `c = Σ_i a i` is nonzero by
nonvanishing on the same pair `(φ₀, f₀)`.
