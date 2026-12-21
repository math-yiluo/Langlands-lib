# Proof of the tame matching of torus cocycle representatives

This module proves `Langlands.Endoscopy.Weighted.TameCocycleMatchingStatement`
([statement page](TameCocycleMatching.md), module `TameCocycleMatching`) as the theorem
`Langlands.Endoscopy.Weighted.tameCocycleMatching`, in the statement's full universe
generality. It assembles the modules `TameSplitting`, `TameFrobenius`, `TameCocycle`,
`TameFrobeniusExponent`, `TameCoordinates` and `TameCocycleValue`; the remaining supporting
modules are `TameKummerField`, `TameNormPoint`, `TameCharacterValue`, `TameUnramifiedPoint`,
`TameKummerNorm` and `GroupScheme/Torus/FixedFieldSplitting`. The representatives are the
unramified cocycles, trivial on inertia, of J.-L. Waldspurger, *Endoscopie et changement de
caractéristique*, §1.8 pp. 12–14 (Lemma 1.8.2 and the lifts chosen through reductions that
follow it), built over a common Kummer field for the two charts, so that the comparison of
the two fields through common tame labels (Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, §7.1) can be read on their character
values.

Notation: `B` is a tame frame of `F` with roots `ϖ_e`, `E_n = F(μ_n, ϖ_n)` is the Kummer field,
`H = Gal(E_n/F(μ_n))`, `q = |k|`, and `N_c(a) = a · Fr(a) ⋯ Fr^{c-1}(a)` is the Frobenius norm.

## Auxiliary results

- `TameFrame.exists_kummerFamily`: for every `ζ ∈ μ_n(k̄)` there is an automorphism `h_ζ` of
  `Ω` that fixes the `n`-th roots of unity, with the residue of `h_ζ(ϖ_n)/ϖ_n` equal to `ζ`.
  Proof: lift the element of `H` attached to `ζ` by `TameFrame.kummerInertiaEquiv` to `Ω`.
- `TameFrame.exists_piece_cocycle`: let `z` be a locally constant cocycle with values in
  `T(Ω)`, trivial on inertia, with `z(Fr) = a` for the Kummer point `a` of
  `TameFrame.exists_piece_frobeniusNorm`. Suppose `N_f(a) = 1` and `f ∣ M`, and that `g` acts
  on the `(q^M - 1)`-th roots of unity of `k̄` as `x ↦ x^{q^c}`. Then `χ(z(g))` lies in the
  tame field, in the graded piece of index `S / n`, with reduction
  `W = ∏_{j < c, ζ} (ζ ^ {q ^ j}) ^ {E(j, ζ)}`. Here `S = Σ_{j < c, ζ} E(j, ζ)` and
  `E(j, ζ) = ⟨(Fr^j h_ζ)⁻¹ χ, x⟩`. Proof: `N_M(a) = 1` by `frobeniusNorm_eq_of_modEq`, so
  `z(g) = N_c(a)` by `TameFrame.cocycle_eq_frobeniusNorm`. Then apply
  `TameFrame.exists_piece_frobeniusNorm`.
- `lcClass_eq_of_val`: two classes with the same image under an isomorphism
  `TorusH1 F Ω T ≃* TorusClasses F Ω T` are equal.
- `LabelledChart.exists_partner`: for two labelled charts over the same label, every
  automorphism `h` of the first separable closure that fixes the `n`-th roots of unity has a
  partner `h'` on the second side. The partner acts on the characters as `h` does
  (`latticeAction`), fixes the `n`-th roots of unity, and its root ratios at every index have
  the same residues as those of `h`. Proof: realize on the second tame field the tame
  operator of the restriction of `h` (`TameFrame.existsUnique_operator`,
  `TameFrame.exists_realizes`), and lift it. Both automorphisms realize the same operator, so
  `LabelledChart.latticeAction_eq_of_realizes` gives the action on characters, and
  `TameFrame.realizes_iff` gives equal residue actions and residues of root ratios. The
  residue action of `h` is trivial on `μ_n(k̄)` (`TameFrame.residueAut_eq_of_roots`). Hence so
  is that of `h'`, and `h'` fixes the `n`-th roots of unity
  (`TameFrame.apply_eq_of_residueAut`).

## Proof of `tameCocycleMatching`

1. The order of the Weyl group is a unit in `k̄` (`WaldspurgerGood.weyl_unit`). Choose one
   index `n` such that `E_n` splits `T` and `E'_n` splits `U`
   (`LabelledChart.exists_common_kummerField_splitting`).
2. Choose arithmetic Frobenius lifts `Fr`, `Fr'` fixing every chosen root
   (`TameFrame.exists_frobenius`). Choose cocharacters `x`, `x'` of `T_{E_n}`, `U_{E'_n}` that
   extend to the chart cocharacters of `y` (`cocharacterLattice.towerExtension_bijective`).
   Their classes in the coinvariants are the projections of `y`. These are the images of the
   classes `c`, `c'`, hence torsion.
3. `TameFrame.exists_tameCocycle` gives Kummer points `a`, `a'` and cocycles `z`, `z'`. These
   are trivial on inertia, with `z(Fr) = a`, `N_f(a) = 1`, `f = ord(Fr|_{E_n}) · n`, and the
   same for `z'`. Their images under every cup-normalized class map are the projections of
   `y`. Since `dA` and `dB` are cup-normalized and injective, `[z] = c` and `[z'] = c'`
   (`lcClass_eq_of_val`). An automorphism fixing the tame field lies in inertia
   (`TameFrame.mem_separableInertia_of_fixes`), which gives `TrivialOffTame`.
4. Matching. Let `g`, `g'` restrict to realizations of a common tame operator `τ`. Then `g`
   and `g'` have the same residue action (`TameFrame.realizes_iff`). Put `M = f f'`.
   `TameFrame.exists_frobenius_exponent` gives `c` such that `g`, and hence `g'`, acts on the
   `(q^M - 1)`-th roots of unity of `k̄` as `x ↦ x^{q^c}`. Take `h_ζ` from
   `TameFrame.exists_kummerFamily` and partners `h'_ζ` from `LabelledChart.exists_partner`.
   `Fr` and `Fr'` act in the same way on characters
   (`LabelledChart.latticeAction_eq_of_residue`: both residue actions are arithmetic
   Frobenius, and both root ratios are `1`). So `Fr^j h_ζ` and `Fr'^j h'_ζ` act in the same
   way on characters (`latticeAction_pow_eq`, `latticeAction_mul_eq`,
   `latticeAction_inv_eq`). By `LabelledChart.pairing_galoisRepresentation`, the exponents
   `E(j, ζ) = ⟨latticeAction (Fr^j h_ζ)⁻¹ χ, y⟩` serve on both sides.
   `TameFrame.exists_piece_cocycle` on both sides puts `χ(z(g))` and `χ(z'(g'))` in the graded
   pieces of the same index with the same nonzero reduction `W`. `SameGradedTerm.of_nonzero`
   concludes.
