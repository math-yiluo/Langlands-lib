# Eigenvectors of a Cartan subalgebra killed by the positive root vectors

The module `Langlands.Algebra.HarishChandra.RootKernelEigenvector` proves
`exists_rootKernel_eigenvector`, the linear algebra that produces a highest weight vector in a
subquotient. It is the existence of the vector `m` in the proof of Wallach, *Real Reductive
Groups I* (1988), Lemma 4.1.3 (printed p. 109), written for operators satisfying the
commutation relations of a right action.

## Statement

Let `𝔤` be a complex Lie algebra (`L`), `𝔥` a Lie subalgebra (`H : LieSubalgebra ℂ L`) and
`Y ∈ 𝔥`. The positive root submodule `positiveRootSubmodule H Y` (module
`CenterBorelInjectivityStatement`) is the sum of the weight spaces `weightSpace L χ` of `𝔥` on
`𝔤` over the weights `χ` with `Re χ(Y) > 0`. Let `M` be a complex vector space with

- a linear map `ρ : 𝔥 → End M` whose values commute,
- a linear map `σ : 𝔤 → End M` with `σ(E) ρ(h) - ρ(h) σ(E) = χ(h) σ(E)` for every weight `χ`
  with `Re χ(Y) > 0`, every `E` in `weightSpace L χ` and every `h ∈ 𝔥`.

These are the relations of a right action: if `σ(E) m = m · E` and `ρ(h) m = m · h`, then
`σ(E) ρ(h) m - ρ(h) σ(E) m = (m · h) · E - (m · E) · h = m · [h, E] = χ(h) m · E`. The
intended example is the transpose of a representation `π` on a dual space,
`σ(E) λ = λ ∘ π(E)`, `ρ(h) λ = λ ∘ π(h)`, for which the left side is `λ ∘ π([h, E])`.

Let `A` and `B` be subspaces of `M`, `A` finite dimensional, both stable under all `ρ(h)` and
under `σ(E)` for `E` in the positive root submodule, with `A ⊄ B`. Then there are `q ∈ A` with
`q ∉ B` and a linear form `λ : 𝔥 → ℂ` such that

- `σ(E) q ∈ B` for every `E` in the positive root submodule, and
- `ρ(h) q - λ(h) q ∈ B` for every `h ∈ 𝔥`.

So the image of `q` in `A / (A ∩ B)` is a nonzero joint eigenvector of `𝔥` killed by the
positive root vectors.

## Proof

- `exists_common_eigenvector_of_finrank_eq`: a family of commuting operators on a nonzero
  finite-dimensional complex vector space has a common eigenvector. By strong induction on the
  dimension: if every operator is a scalar, any nonzero vector works; otherwise an operator
  that is not a scalar has an eigenspace that is proper, nonzero and stable under all the
  others, and the induction hypothesis applies to it.
- `inducedEnd` is the operator induced on the subquotient `A / (A ∩ B)` (as the quotient of `A`
  by `B.comap A.subtype`) by an operator preserving `A` and `B`; `inducedEnd_mk` and
  `inducedEnd_mk_eq_mk` compute it on classes.
- Main argument. On `Q = A / (A ∩ B)`, which is nonzero and finite dimensional, let `ρ_Q` be the
  induced action of `𝔥`; its values commute. The operator `ρ_Q(Y)` has finitely many
  eigenvalues (`Module.End.finite_hasEigenvalue`) and at least one (`ℂ` is algebraically
  closed), so it has an eigenvalue `ν` of least real part. If `E` has weight `χ` with
  `Re χ(Y) > 0` and `y` lies in the eigenspace of `ν`, the relation gives
  `ρ_Q(Y) σ_Q(E) y = (ν - χ(Y)) σ_Q(E) y`; since `Re(ν - χ(Y)) < Re ν`, the minimality of `ν`
  forces `σ_Q(E) y = 0`. The eigenspace of `ν` is stable under every `ρ_Q(h)`, so it contains a
  common eigenvector `y` of `𝔥`. The eigenvalues of `y` form a linear form `λ`, obtained as
  `h ↦ φ(ρ_Q(h) y)` for a linear form `φ` with `φ(y) = 1`. Any lift `q ∈ A` of `y` has the
  required properties; the condition on the positive root submodule follows from the one on
  each weight space by induction over the two suprema (`Submodule.iSup_induction`).
