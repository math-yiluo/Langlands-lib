# The first obstruction for a regular elliptic element

`Langlands.Stabilization.Elliptic.firstObstruction` proves
[`FirstObstructionStatement`](FirstObstruction.md), the regular torus case of R. E. Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), §§6.2–6.3, pp. 381–382. Let `r` be a
regular elliptic datum over a number field `F`, and let `γA ∈ G(𝔸_F)` have the geometric
conjugacy class of `ψ(γ₀)`. Then exactly one class `y` satisfies `r.HasFirstClass γA y`, and
`r.HasFirstClass γA 1` holds exactly when some point of `D(𝔸_F)` conjugates `γA` to a rational
point of `G` (`r.MeetsByDerived γA`).

The proof combines three results.

- `RegularDatum.existsUnique_hasFirstClass` (module `FirstObstructionClass`) gives existence
  and uniqueness. Its proof chooses `g ∈ D(F̄ ⊗ 𝔸_F)` with `d(g) γA d(g)⁻¹` equal to the
  diagonal image of `ψ(γ₀)`. It then reads the defects `g σ(g)⁻¹ h_σ` in the simply connected
  torus and shows that they form a locally constant cocycle modulo `T(F̄)`. Different choices
  change this cocycle by a coboundary.
- `RegularDatum.meetsByDerived_of_hasFirstClass_one` (module `FirstObstructionMeets`) proves
  that a trivial class gives the conjugation. Triviality lets one change `g` by a lift of a
  torus point so that every `g σ(g)⁻¹` is a diagonal point of `D(F̄ ⊗ 𝔸_F)`. The Hasse
  principle for the simply connected group `D` (module `FirstObstructionHasse`) then writes
  `g = c · a` with `c ∈ D(F̄)` and `a ∈ D(𝔸_F)`. Over `F̄ ⊗ 𝔸_F` the point `d(a) γA d(a)⁻¹`
  is the diagonal image of `d(c)⁻¹ ψ(γ₀) d(c)`, and Galois descent (module
  `FirstObstructionDescent`) makes it a rational point of `G`.
- `RegularDatum.hasFirstClass_one_of_meetsByDerived` (module `FirstObstructionVanishing`)
  proves the converse. A rational point conjugate to `γA` by `D(𝔸_F)` is conjugate to
  `ψ(γ₀)` over `F̄` by a point of `D(F̄)`, by injectivity of geometric conjugacy classes under
  extension of algebraically closed fields. Using the resulting conjugator in the
  construction makes the cocycle trivial.

The hypothesis on the geometric class of `γA` is used for existence and in the converse
direction. The forward direction uses only the witness of `HasFirstClass γA 1`.
