# The formal degree of a finite-dimensional representation of a group compact modulo its centre

The module `Langlands.Representation.CompactCentralFormalDegree` proves
`Langlands.Representation.isCentralFormalDegree_of_compactSpace`.

## Statement

Let `G` be a topological group whose central quotient `Q = G ⧸ Z(G)` is compact and carries its
Borel σ-algebra, let `ν` be a Haar measure on `Q` of total mass `M = ν(Q)`, and let `τ` be a
smooth irreducible representation of `G` on a finite-dimensional complex vector space `W` of
dimension `N`. Then

`IsCentralFormalDegree ν τ (N / M)`,

with `M` read as the real number `(ν Set.univ).toReal`. That is, `N / M > 0` and for all
`v₁, v₂ ∈ W` and smooth linear forms `ℓ₁, ℓ₂` the function
`gZ ↦ ℓ₁(τ(g) v₁) ℓ₂(τ(g⁻¹) v₂)` on `Q` is `ν`-integrable with

`∫_Q ℓ₁(τ(g) v₁) ℓ₂(τ(g⁻¹) v₂) dν = (M / N) ℓ₂(v₁) ℓ₁(v₂)`.

The predicate `IsCentralFormalDegree` is the one of
`Langlands.BaseChange.CentralQuotientFormalDegree`.

## Proof

These are the Schur orthogonality relations of a compact group, for an irreducible representation
on which the centre acts by scalars. The proof in Lean runs as follows.

1. *Schur's lemma.* Every endomorphism of `W` commuting with `τ` is a scalar
   (`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`). In
   particular each central element acts by a scalar.
2. *The averaged vector.* For `y ∈ W`, the map `g ↦ ℓ₂(τ(g⁻¹) y) τ(g) v₁` is locally constant
   (`Hecke.orbitMap_locallyConstant`). It is invariant under right multiplication by the centre,
   because the two central scalars cancel. So it descends to a continuous function on the compact
   space `Q`, integrable for `ν`. `W` is given the norm transported from `ℂ^N` along a basis to
   form these vector-valued integrals.
3. *The averaged operator.* `A y = ∫_Q ℓ₂(τ(g⁻¹) y) τ(g) v₁ dν(gZ)` is linear in `y`. It commutes
   with `τ` by left invariance of `ν` (`integral_mul_left_eq_self`), so `A = s · 1` for a scalar
   `s`.
4. *The trace.* At each point `gZ`, the operator `y ↦ ℓ₂(τ(g⁻¹) y) τ(g) v₁` has rank at most one
   (it is zero when `v₁ = 0`) and trace `ℓ₂(v₁)`. Integrating the trace in a basis gives `tr A = M ℓ₂(v₁)`. Since `tr A = s N`, we
   get `s = M ℓ₂(v₁) / N`.
5. *The coefficient integral.* `ℓ₁` commutes with the integral, so
   `∫_Q ℓ₁(τ(g) v₁) ℓ₂(τ(g⁻¹) v₂) dν = ℓ₁(A v₂) = s ℓ₁(v₂) = (M / N) ℓ₂(v₁) ℓ₁(v₂)`.

## Use

For the units `Dˣ` of a central division algebra over a nonarchimedean local field, `Dˣ ⧸ Z(Dˣ)`
is compact and irreducible smooth representations are finite-dimensional. The theorem then gives
the formal degree of such a representation explicitly, for the Haar measure obtained from a
compatible quotient measure. `Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace`
uses it this way.
