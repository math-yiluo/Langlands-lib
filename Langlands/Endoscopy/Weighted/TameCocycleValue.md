# Character values of Frobenius norms of the Kummer point as graded monomials

Notation as in the modules `TameKummerNorm` and `TameCoordinates`: `B` is a tame frame of
`F` with roots `ϖ_e`, `E_n = F(μ_n, ϖ_n)` the Kummer field, `H = Gal(E_n/F(μ_n))`, `T` an
`F`-torus split over `E_n`, `x` a cocharacter of `T_{E_n}`, and `a ∈ T(Ω)` a point with
`χ(a) = ∏_{r ∈ H} φ_χ(r)`, where `φ_χ(r) = r(ϖ_n) ^ ⟨χ, r x⟩`. Let `Fr` be an automorphism
fixing every `ϖ_e` whose residue action is the arithmetic Frobenius `x ↦ x^q`, and
`N_c(a) = a · Fr(a) ⋯ Fr^{c-1}(a)`.

This module writes `χ(N_c(a))` as an explicit graded monomial in the tame field. The data
it uses are the exponents `E(j, ζ) = ⟨(Fr^j h_ζ)⁻¹ χ, x⟩` and the roots of unity `ζ` of
`k̄`. The automorphisms `h_ζ` index `H` by the `n`-th roots of unity of `k̄`. Over two fields,
these data can be matched through tame coordinates (module `TameCoordinates`). This is the
evaluation of the unramified representative of Waldspurger, *Endoscopie et changement de
caractéristique*, §1.8, in coordinates.

## Results

- `TameFrame.restrictNormal_mem_kummerInertia_of_fixes`: an automorphism of `Ω` fixing the
  `n`-th roots of unity restricts to an element of `H`.
- `TameFrame.kummerRoot_restrictNormal`: the root of unity of `k̄` attached to the
  restriction of `h` to `E_n` (`TameFrame.kummerRoot`) is the residue of the root ratio
  `h(ϖ_n)/ϖ_n`.
- `TameFrame.geometricValue_frobeniusNorm_eq_prod`: let `h_ζ`, for `ζ ∈ μ_n(k̄)`, be
  automorphisms fixing the `n`-th roots of unity of `Ω`, with residue of `h_ζ(ϖ_n)/ϖ_n`
  equal to `ζ`. Then
  `χ(N_c(a)) = ∏_{j < c} ∏_{ζ ∈ μ_n(k̄)} (Fr^j h_ζ)(ϖ_n) ^ ⟨(Fr^j h_ζ)⁻¹ χ, x⟩`.
  Proof: `TameFrame.geometricValue_frobeniusNorm` gives the product over `j < c` and
  `r ∈ H` of `φ_χ(Fr^j r)`. The map `ζ ↦ h_ζ|_{E_n}` is a bijection from `μ_n(k̄)` onto
  `H`, with inverse `TameFrame.kummerRoot` (injective on `H` by
  `TameFrame.kummerRoot_injOn`). Then `TameFrame.kummerFactor_restrictNormal` evaluates each
  factor.
- `TameFrame.exists_piece_frobeniusNorm`: under the same hypotheses, let `G` be a tame
  grading of `B`, and let `E(j, ζ) = ⟨(Fr^j h_ζ)⁻¹ χ, x⟩`. Then `χ(N_c(a))` is an element
  `y` of the tame field. It lies in the graded piece of index `S / n` with
  `S = Σ_{j < c, ζ} E(j, ζ)`, and its reduction there is
  `W = ∏_{j < c, ζ} (ζ ^ {q ^ j}) ^ {E(j, ζ)}`. Proof: `(Fr^j h_ζ)(ϖ_n) = u_{j,ζ} ϖ_n`,
  where the root ratio `u_{j,ζ}` is an `n`-th root of unity of `F^ur`. Its residue is
  `ζ ^ {q ^ j}` (`TameFrame.residue_galRootRatio_mul_of_fixes` and
  `arithmetic_pow_apply`). By `TameFrame.prod_mul_root_zpow`, the product is
  `B.power (S / n) · G.teich(W)`. This is the element of the graded piece with reduction
  `W` given by `TameGrading.lift_mem`.
