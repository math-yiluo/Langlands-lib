# Vanishing of the Dolbeault cohomology and index off the infinitesimal character: the proof

Lean module: `Langlands.Representation.Archimedean.DolbeaultVanishing`. It proves
`Langlands.Archimedean.dolbeaultVanishing : DolbeaultVanishingStatement` (statement and notation
in `DolbeaultVanishingStatement.md`).

## Inputs

- *The homotopy for the centre* (module `DolbeaultCentreHomotopy`). Fix right derivative data
  `R` for `𝔤 = (𝔨 ⊕ 𝔭⁺) ⊕ 𝔭⁻` (`exists_rightDerivativeData`, with `isCompl_kPlus_minus`). The
  operators `HermitianGrading.homotopy σ R z u π q` map cochains to cochains (`homotopy_mem`). On
  cochains they satisfy:
  - `(d̄h + hd̄)c = z_V ∘ c − c ∘ (1 ⊗ u_E)` in degree `q + 1` (`homotopy_identity_succ`);
  - `hd̄c = z_V ∘ c − c ∘ u_E` in degree `0` (`homotopy_identity_zero`).

  With `u_E = μ · 1`, the right side is `T ∘ c` for `T = z_V − μ`.
- *The differential.* `d̄` preserves the cochains and `d̄ ∘ d̄ = 0`. The proof takes both from the
  first two components of `dolbeaultCasimirHomotopy` (module `DolbeaultCasimirHomotopy`), applied
  to the empty family `a = b : Fin 0 → 𝔤`. For it, the three Casimir hypotheses hold trivially,
  and those two components do not involve the family. The naturality component is instantiated at
  `V` only to fix its universe level.
- *Auxiliary results* of the module `DolbeaultCasimirVanishing`:
  - `compAlternatingMap_mem_dolbeaultCochains`;
  - `dolbeaultDifferential_compAlternatingMap`;
  - `alternatingMap_eq_zero_of_finrank_lt`;
  - `sum_neg_one_pow_mul_finrank_eq_zero` (Euler characteristic of a finite exact complex).

## The proof

1. *`T` commutes with `𝔤` and `K`.* `z` is central, so `ι(X) z = z ι(X)`. Applying
   `U(𝔤) → End(V)` gives `π(X) z_V = z_V π(X)`. For `k ∈ K`, `ρ(k) z_V v = (Ad(k) z)_V ρ(k) v`
   (`lift_envelopingAd`, from `hcov`), and `Ad(k) z = z`.
2. *The inverse.* `T` is bijective by hypothesis. `S = T⁻¹` also commutes with every `π(X)` and
   every `ρ(k)`, by injectivity of `T`.
3. *Degree `0`.* If `c ∈ C^0` and `d̄c = 0`, then `T ∘ c = h(d̄c) = 0`, so `c = 0`.
4. *Degree `q + 1`.* If `w ∈ C^{q+1}` and `d̄w = 0`, put `w' = S ∘ w`. Then `w' ∈ C^{q+1}` and
   `d̄w' = S ∘ d̄w = 0`, so `w = T ∘ w' = d̄(h w')` with `h w' ∈ C^q`.
5. *Cohomology and index.* These follow from steps 3 and 4 exactly as in
   `DolbeaultCasimirVanishing.md`:
   - every cocycle is a coboundary, so `dolbeaultCohomology q` is a subsingleton;
   - the restricted differentials `d_q : C^q → C^{q+1}` satisfy `ker d₀ = 0` and
     `ker d_{q+1} = im d_q`, and `C^{dim 𝔭⁻ + 1} = 0`. If every `C^q` is finite-dimensional,
     `dolbeaultIndex = 0`.

## Relation to the literature

This is the standard consequence of a homotopy formula for the action of the centre. The
bijective shift `T = z_V − μ·id_V` acts on the Dolbeault complex by postcomposition. The homotopy
of `DolbeaultCentreHomotopyStatement` makes this action zero on cohomology, while postcomposition
with `T⁻¹` induces its inverse there; so every cohomology group is zero. For the role of the Casselman–Osborne theorem in such vanishing statements, see A. Knapp and
D. Vogan, *Cohomological Induction and Unitary Representations*, Princeton 1995, Theorem 4.149
(printed p. 312). The literature for the statement is cited in `DolbeaultVanishingStatement.md`.
