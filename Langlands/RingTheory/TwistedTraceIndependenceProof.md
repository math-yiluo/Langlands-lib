# Proof: the twisted Hattori–Stallings trace does not depend on the dual family

The module `Langlands.RingTheory.TwistedTraceIndependenceProof` proves the
statement `Langlands.TwistedTraceIndependenceStatement` (module
`Langlands.RingTheory.TwistedTraceIndependenceStatement`) by the theorem
`Langlands.twistedTraceIndependence`, with the universe parameters `u`, `v`,
`w` of the statement free.

## The statement

For a ring `B`, a ring endomorphism `θ`, a finitely generated projective
left `B`-module `P`, a `θ`-semilinear `φ : P → P` and a finite family
`x_i ∈ P`, `f_i : P →ₗ[B] B` (indexed by a finite type `ι`) with
`Σ_i f_i(y) • x_i = y` for all `y`:
`twistedTraceOfFamily x f φ = twistedTrace φ`.

## The proof

The theorem applies `twistedTraceOfFamily_eq_twistedTrace` (module
`Langlands.RingTheory.TwistedHattoriStallingsTrace.ChangeOfFamily`), which
compares the given family with the family `FiniteDualFamily.choose B P` used
to define `twistedTrace`. The comparison is the computation
`twistedTraceOfFamily_comp_eq_comp` with the linear map `id` and the
semilinear map `φ`: for dual families `(x_i, f_i)` and `(y_j, g_j)`,

`f_i(φ(x_i)) = Σ_j θ(g_j(x_i)) * f_i(φ(y_j))`, whose class is that of
`Σ_j f_i(φ(y_j)) * g_j(x_i)` by the relation `[θ a * c] = [c * a]`;

summing over `i` and using the linearity of `g_j`, the class of
`Σ_i f_i(φ(x_i))` is that of `Σ_j g_j(Σ_i f_i(φ(y_j)) • x_i) = Σ_j g_j(φ(y_j))`.
No property of `θ` beyond being a ring endomorphism is used.

## Sources

For `θ = id` this is the independence of the Hattori–Stallings trace of the
presentation: A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25
(1965), 113–120; J. Stallings, *Centerless groups — an algebraic formulation
of Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196 (sections on traces of endomorphisms of finitely generated projective
modules). These papers are cited without page numbers. The twisted statement is the direct generalization, with
the computation above.
