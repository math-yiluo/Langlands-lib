# Tame coordinates of automorphisms, lattice actions and monomial values

Let `F` be a nonarchimedean local field with separable closure `Ω`, maximal unramified
extension `F^ur` with ring of integers `O`, and a tame frame `B` with roots `ϖ_e` of the
uniformizer. Every `g ∈ Gal(Ω/F)` has *tame coordinates*: its residue action
`B.residueAut g ∈ Gal(k̄/k)` and the residues of the root ratios
`B.galRootRatio g e = g(ϖ_e)/ϖ_e ∈ O`. By `TameFrame.realizes_iff` (module
`TameOperatorProof`), these coordinates are the data of the tame operator realized by the
restriction of `g` to the tame field. This module collects the facts about these
coordinates needed to compare the values of tame cocycles over two fields, as in
Waldspurger, *Endoscopie et changement de caractéristique*, §1.8, where unramified
cocycles over two fields with the same residue data are compared.

## Results

### Rational exponents

- `TameIndex.not_dvd_den_div n S`: for an index `n` prime to `p` and `S ∈ ℤ`, the
  denominator of `S / n` is prime to `p`. It divides `n` (`Rat.den_dvd`).
- `TameIndex.eq_num_mul n S`: if `S / n = a / d` in lowest terms, then `S = a · (n / d)`.

### One field

- `TameFrame.apply_eq_of_residueAut`: if `g` and `h` have the same residue action on the
  `N`-th roots of unity of `k̄` (`N` prime to `p`), they agree on the `N`-th roots of unity
  of `Ω`. Proof: such a root `ζ` lies in `O`; the images `g ζ`, `h ζ` are `N`-th roots of
  unity of `O` with the same residue (`TameFrame.residueAut_apply`), hence equal
  (`fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq`, Hensel's lemma).
- `TameFrame.pow_apply_root`: powers of an automorphism fixing every `ϖ_e` fix every `ϖ_e`.
- `TameFrame.galRootRatio_mul_of_fixes`: if `f` fixes every `ϖ_e`, then the root ratio of
  `f h` at `e` is `f` applied to the root ratio of `h` at `e`, since
  `f h (ϖ_e) = f(u ϖ_e) = f(u) ϖ_e`. `TameFrame.residue_galRootRatio_mul_of_fixes` gives
  the residue form: the residue of the root ratio of `f h` is the residue action of `f`
  applied to the residue of the root ratio of `h`.
- `TameFrame.kummerFactor_restrictNormal`: for the Kummer factor
  `φ_χ(r) = r(ϖ_n) ^ ⟨χ, r x⟩` of the module `TameUnramifiedPoint` and `σ ∈ Gal(Ω/F)`,
  `φ_χ(σ|_{E_n}) = σ(ϖ_n) ^ ⟨σ⁻¹ χ, x⟩`. This is `TameFrame.kummerFactor_galois` (module
  `TameKummerNorm`) at the identity.
- `TameFrame.prod_mul_root_zpow`: let `G` be a tame grading of `B` (module `TameGrading`),
  and let `u_i ∈ O` be `n`-th roots of unity and `E_i ∈ ℤ` for `i` in a finite set. Then
  `∏_i (u_i ϖ_n) ^ {E_i} = B.power (S / n) · G.teich(W)`, where `S = Σ_i E_i` and
  `W = ∏_i ū_i ^ {E_i} ∈ k̄`. Proof: the compatibility of the roots gives
  `ϖ_n ^ S = ϖ_d ^ a = B.power (S / n)` for `S / n = a / d` in lowest terms. The unit
  `∏ u_i ^ {E_i}` and `G.teich(W)` are roots of unity of `O` of order prime to `p`
  (`TameGrading.teich_order`) with the same residue `W`. By Hensel's lemma they are equal.

### Lattice actions

For a torus `T` over `F` and a lattice `X` identified with its characters by `e`,
`latticeAction e g = e⁻¹ ∘ g ∘ e` (module `Ngo.Nonstandard.TorusRealization`).

- `latticeAction_mul`, `latticeAction_one`: it is multiplicative and unital.
- `latticeAction_inv_eq`, `latticeAction_mul_eq`, `latticeAction_pow_eq`: for two tori,
  over two fields, with identifications `e`, `e'` of the same lattice, the pairs
  `(g, g')` with `latticeAction e g = latticeAction e' g'` are closed under inverses,
  products and powers.
- `LabelledChart.latticeAction_eq_of_residue`: for two labelled charts over a common
  list, with the order of the Weyl group invertible in `k̄`, automorphisms `g`, `g'` of the
  two separable closures with the same residue action and the same residues of root ratios
  at every index act in the same way on the characters. Proof: the restriction of `g` to the
  tame field realizes a unique tame operator `τ` (`TameFrame.existsUnique_operator`). By
  `TameFrame.realizes_iff`, the restriction of `g'` realizes `τ` too, and
  `LabelledChart.latticeAction_eq_of_realizes` (module `TameSplitting`) applies.
- `LabelledChart.pairing_galoisRepresentation`: in a labelled chart,
  `⟨σ (e χ), y⟩ = ⟨latticeAction e σ χ, y⟩_D`, by `LabelledChart.pairing`.
