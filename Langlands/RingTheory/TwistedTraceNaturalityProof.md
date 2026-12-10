# Proof: naturality of the twisted trace under extension of scalars

The module `Langlands.RingTheory.TwistedTraceNaturalityProof` proves the
statement `Langlands.TwistedTraceNaturalityStatement` (module
`Langlands.RingTheory.TwistedTraceNaturalityStatement`) by the theorem
`Langlands.twistedTraceNaturality`, with the universe parameters `u`, `v`,
`u'`, `w'` of the statement free.

## The statement

For `u : B →+* B'` and a `u`-semilinear `ι : P → Q` with
`IsExtensionOfScalars u ι` (`Q = B' ⊗_B P`, `ι x = 1 ⊗ x`, given by its
universal property), `P` finitely generated projective:

1. `Q` is finitely generated projective over `B'`;
2. for ring endomorphisms `θ`, `θ'` with `u ∘ θ = θ' ∘ u`, every
   `θ`-semilinear `φ` on `P` has exactly one `θ'`-semilinear `φ'` on `Q`
   with `φ' (ι x) = ι (φ x)`;
3. for such `φ`, `φ'`, `twistedTrace φ' = TwistedCocentre.map θ u hu (twistedTrace φ)`.

## The proof

The three clauses are `IsExtensionOfScalars.finite_projective`,
`IsExtensionOfScalars.existsUnique_semilinear` and
`twistedTrace_eq_map_of_isExtensionOfScalars` (module
`Langlands.RingTheory.TwistedHattoriStallingsTrace.ExtensionOfScalars`). All
three rest on `IsExtensionOfScalars.exists_dualFamily`: for the chosen dual
family `(x_i, f_i)` of `P`, the universal property extends each `u ∘ f_i` to
a `B'`-linear form `f'_i` on `Q`, and `(ι x_i, f'_i)` is a dual family of
`Q`, because the `B'`-linear map `q ↦ Σ_i f'_i(q) • ι(x_i)` is the identity
on `ι(P)` and hence, by the uniqueness in the universal property, everywhere.

1. A module with a finite dual family is finitely generated and projective.
2. `φ'` is `q ↦ Σ_i θ'(f'_i(q)) • ι(φ(x_i))`: this map is
   `θ'`-semilinear, and on `ι y` it equals `ι(φ y)` by `u ∘ θ = θ' ∘ u`.
   Any `θ'`-semilinear `φ'` with `φ' ∘ ι = ι ∘ φ` is given by this formula
   (expand `q` in the dual family), which proves uniqueness.
3. The trace of `φ'` computed with the dual family `(ι x_i, f'_i)` (by the
   independence of the family) is the class of
   `Σ_i f'_i(ι(φ(x_i))) = u(Σ_i f_i(φ(x_i)))`, which is the image under
   `TwistedCocentre.map` of the class defining `twistedTrace φ`.

The instances `Module.Finite B' Q` and `Module.Projective B' Q` in clause 3
are those of the statement; as they are propositions, any instances give the
same trace.

## Sources

For `θ = id`, the compatibility of the Hattori–Stallings trace with change of
rings: A. Hattori, *Rank element of a projective module*, Nagoya Math. J. 25
(1965), 113–120; J. Stallings, *Centerless groups — an algebraic formulation
of Gottlieb's theorem*, Topology 4 (1965), 129–134; H. Bass, *Euler
characteristics and characters of discrete groups*, Invent. Math. 35 (1976),
155–196 (sections on traces of endomorphisms of finitely generated projective
modules). These papers are cited without page numbers. The twisted statement is the direct generalization.
