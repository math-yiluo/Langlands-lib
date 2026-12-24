# Tame generation of the transport action: proof

Module `Langlands.Endoscopy.Weighted.FacetTransportGenerationProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.TransportGenerationStatement`
(module `Langlands.Endoscopy.Weighted.FacetGeometricPieces`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.transportGeneration`. Let `k` be a finite
field of characteristic `p` and `q = Nat.card k`, and let a chart
`C : Chart R P` realize a transport table `t : Transport R k`
(`C.Realizes t`) at a position `v` (`t.Position v`) whose root values
`v(a)`, `a ∈ R`, have denominators prime to `p`. The theorem produces inertia
operators `τ₀`, `τ₁` (both with trivial Galois part), an integer `m > 0` with
`(m : k) ≠ 0` and a primitive `m`-th root of unity `ζ` such that

- the multiplier of `τ₀` at a depth `s` with `s * m = n ∈ ℤ` is `ζ ^ n`;
- `(t.act v τ₀)^[m] = id` and `t.weight τ₀ ^ m = 1`;
- every inertia operator `τ` acts as an iterate `(t.act v τ₀)^[c]`, and its
  multipliers at depths in `m⁻¹ ℤ` are the `c`-th powers of those of `τ₀`;
- `t.act v τ₁ = id`, and a tame depth `s` at which `τ₁` has multiplier `1`
  lies in `m⁻¹ ℤ`;
- the Frobenius relations: `t.frobenius (frobeniusOperator k)` conjugates
  `t.act v τ₀` to `(t.act v τ₀)^[q]`, and `t.weight (frobeniusOperator k)`
  conjugates `t.weight τ₀` to `t.weight τ₀ ^ q`.

Notation: `K = SeparableClosure F`, `Γ = Gal(K/F)`, and for a tame operator
`τ` we write `γ = τ.gamma` and `ζ_e = τ.zeta.component e` for a tame index `e`
(a positive integer prime to `p`). `⟨1, w⟩` is the inertia operator with
trivial Galois part and family of roots of unity `w`. The composite of
`τ₁, τ₂` is the operator `τ₃` with `γ₃ = γ₁ γ₂` and
`ζ₃,e = γ₁(ζ₂,e) · ζ₁,e`; this is the operator realized by a product of
realizers (below).

The idea. Every tame operator is realized by an element of `Γ`, and the clauses
of `Chart.Realizes` turn the products in `Γ` into a composition law for the
transport data. One open normal subgroup `N` of `Γ` acts trivially on the
weights and the root vectors of the chart; the image of inertia in the finite
group `Γ/N` has order prime to `p`. This gives an integer `M` prime to `p`
such that the action of `⟨1, ζ⟩` depends only on the root of unity `ζ_M`. A
family `ξ` of primitive roots of unity then gives `τ₀ = ⟨1, ξ⟩`,
`τ₁ = ⟨1, ξ ^ M⟩`, `m = M` and `ζ = ξ_M`. All helper results are in the
namespace `Langlands.Endoscopy.Weighted.Facet.TransportGeneration`.

## Compatible families of roots of unity

`component_mul`, `component_one`, `component_pow`, `component_inv` and
`component_ne_zero` compute the components of products, powers and inverses
in the group `TameRoots L p`. `exists_pow_eq`: if `ζ_M = 1` then `ζ = w ^ M`
for the family `w_e = ζ_{eM}` (built with `mkTameRoots`; its compatibility and
the identity `w_e ^ M = ζ_e` both come from
`tameRoots_component_pow_div`).

## Multipliers

- `multiplier_eq_of_dvd`: if the denominator of `r` divides a tame index `e`,
  the multiplier of `τ` at `r` is `ζ_e ^ (num r · e / den r)`.
- `multiplier_add` and `tame_add`: at depths `r`, `s` with denominators prime
  to `p`, the denominator of `r + s` is prime to `p` and the multiplier at
  `r + s` is the product of the multipliers at `r` and `s`. The proof computes
  all three through the component at the index `den r · den s`.
- `multiplier_comp`: the multiplier of a composite is
  `γ₁(multiplier of τ₂) · (multiplier of τ₁)`.
- `den_dvd_of_mul_eq` and `multiplier_of_mul_eq`: if `s · M = n ∈ ℤ` then
  `den s ∣ M`, `n = num s · (M / den s)`, and the multiplier of `τ` at `s` is
  `ζ_M ^ n`.
- `arithmeticFrobenius_apply`: the Galois part of `frobeniusOperator k` is
  `z ↦ z ^ q`.

## Galois realizers

- `realizedBy_iff`: `σ ∈ Γ` realizes `τ` exactly when its residue automorphism
  is `γ` and the residues of its root ratios `B.galRootRatio σ e` are the
  components `ζ_e`. One direction is `TameFrame.realizes_iff`; for the other,
  restrict `σ` to the normal tame field `B.tameField`.
- `realizedBy_congr`: realizing depends only on the restriction to the tame
  field.
- `realizedBy_mul`: if `g₁` realizes `τ₁` and `g₂` realizes `τ₂`, then
  `g₁ g₂` realizes their composite. Indeed
  `(g₁ g₂)(root e) = g₁(ratio(g₂, e)) · ratio(g₁, e) · root e`, and the
  residue of `g₁(x)` for an unramified integer `x` is `γ₁` applied to the
  residue of `x`.
- `realizedBy_one` and `realizedBy_pow`: `1` realizes `⟨1, 1⟩`, and if `g`
  realizes `⟨1, w⟩` then `g ^ n` realizes `⟨1, w ^ n⟩`.

## Root data and the semilinear action

- `root_smul_eq`: root vectors are independent, because `C.expand` is
  injective: `x • C.root b = y • C.root b'` with `x ≠ 0` forces `b = b'` and
  `x = y`.
- `data_mul`: if `g₁`, `g₂`, `g₁ g₂` realize `τ₁`, `τ₂`, `τ₃`, then
  `t.index τ₃ = t.index τ₁ ∘ t.index τ₂` and
  `t.residue τ₃ a = τ₁.onGrade (t.shift τ₂ a) (t.residue τ₂ a) ·
  t.residue τ₁ (t.index τ₂ a)`. The multiplier clause of `Chart.Realizes`
  gives `g₂ • C.root a = c₂ • C.root (t.index τ₂ a)` and the same for `g₁`,
  so `(g₁ g₂) • C.root a = g₁(c₂) c₁ • C.root (t.index τ₁ (t.index τ₂ a))`.
  Comparing with the clause for `g₁ g₂` by `root_smul_eq` gives the index and
  `c₃ = g₁(c₂) c₁`. The position equations make the shifts add up, and the
  leading coefficients multiply (`HasLead.map`, `HasLead.mul`,
  `HasLead.reduce_eq`, module `Langlands.Endoscopy.Weighted.FacetLiftGradeProof`).
- `trivial_of_fix`: an element of `Γ` that realizes `τ`, lies in the kernel of
  the weight homomorphism `WeightImage.weightHom ht` and fixes every root
  vector gives `t.weight τ = 1`, a trivial index permutation and residues
  `1`. The coefficient `c` is `1` by `root_smul_eq`, the shift is `0` by the
  position equations, and a lead of `1` at depth `0` has residue `1`.
- `sAct t v τ` is the semilinear action of an arbitrary tame operator: the
  character coordinate `z.1` goes to `γ ∘ z.1 ∘ (t.weight τ)⁻¹`, and the root
  coordinate at `b = t.index τ a` is
  `t.residue τ a · (multiplier of τ at -v(a)) · γ(z.2 a)`. For an inertia
  operator it is `t.act v` (`sAct_inertia`, by definition), and for
  `frobeniusOperator k` it is `t.frobenius` (`sAct_frobenius`, the multiplier
  being `1`).
- `sAct_mul`: at a position with tame root values, for the composite `τ₃` of
  `τ₁` and `τ₂`, `t.weight τ₃ = t.weight τ₁ * t.weight τ₂` and
  `sAct t v τ₃ = sAct t v τ₁ ∘ sAct t v τ₂`. Realizers `g₁`, `g₂` exist
  (`WeightImage.exists_realizer`), `g₁ g₂` realizes `τ₃` by `realizedBy_mul`,
  the weights compose by `WeightImage.weight_mul`, and the root coordinates
  compose by `data_mul`, `multiplier_comp` and the additivity of the
  multiplier of `τ₁` over `-v(t.index τ₂ a) = t.shift τ₂ a + (-v(a))`. Here
  all three depths have denominators prime to `p`.

## The finite level

`finite_level`: there is a tame index `M`, divisible by every denominator of
`v(a)`, such that `t.act v ⟨1, ζ⟩ = id` and `t.weight ⟨1, ζ⟩ = 1` whenever
`ζ_M = 1`.

- `LeviCoverIndexProof.exists_finite_fixing` gives a finite extension `E` of
  `F` whose fixing subgroup fixes the chart's element `C.g`, and
  `GroupScheme.torusLatticeGaloisContinuity` gives a finite extension `L` over
  which the Galois action on the torus lattice is trivial. The fixing subgroup
  of `E ⊔ L` lies in the kernel of `WeightImage.weightHom ht`
  (`WeightImage.weight_eq_one`), so that kernel is open.
- `S` is the intersection of that kernel with the stabilizers of the root
  vectors `C.root a`. Those are open (`isOpen_stabilizer`) and finite in
  number, so `S` is open. The fixing subgroup of the tame field lies in `S`.
  Its elements realize the same operators as `1` (`realizedBy_congr`), so they
  act trivially on weights, and they fix the root vectors (the `tame` clause
  of `Chart.Realizes`). That fixing subgroup is normal
  (`fixingSubgroup_tameField_normal`), so it also lies in the normal core `N`
  of `S`. `N` is open (`isOpen_normalCore`) and so of finite index.
- By `TameFrame.not_dvd_card_inertia_map`, the image `J` of the inertia group
  in `Γ/N` has order prime to `p`. Put `M = |J| · ∏_{a ∈ R} den v(a)`, which
  is prime to `p` by the tameness of the root values.
- Let `ζ_M = 1`. Write `ζ = w ^ M` (`exists_pow_eq`) and let `g` realize
  `⟨1, w⟩`. Then `g` is in the inertia group (`TameFrame.residueAut_eq_one_iff`),
  so `g ^ M ∈ N ⊆ S`, and `g ^ M` realizes `⟨1, ζ⟩` (`realizedBy_pow`).
  `trivial_of_fix` gives trivial weight, index and residues. The multiplier at
  `-v(b)` is a power of `ζ_M = 1` by `multiplier_eq_of_dvd`, because
  `den v(b)` divides `M`. So `t.act v ⟨1, ζ⟩ = id`.

## A generator

- `tameFactorial p j` is the product of the integers in `1, …, j` that are
  prime to `p`. It is positive and prime to the prime `p`, it divides
  `tameFactorial p j'` for `j ≤ j'`, and every `e > 0` prime to `p` divides
  `tameFactorial p e` (`tameFactorial_pos`, `not_dvd_tameFactorial`,
  `tameFactorial_dvd_of_le`, `dvd_tameFactorial`).
- `exists_primitive_lift`: if `n ∣ n'`, `n' > 0` is prime to `p`, and `g` is a
  primitive `n`-th root of unity in the algebraic closure of `k`, then some
  primitive `n'`-th root `h` has `h ^ (n'/n) = g`. Take a primitive `n'`-th
  root `ρ`. Then `g = (ρ ^ (n'/n)) ^ i` with `i` a unit modulo `n`. Lift `i`
  to a unit `u` modulo `n'` (`ZMod.unitsMap_surjective`) and set `h = ρ ^ u`.
- `primSeq k j` is a sequence of primitive roots of unity of orders
  `tameFactorial p j`, each a power of the next (`primSeq_succ_pow`,
  `primSeq_pow_of_le`).
- `exists_generator`: the family `ξ_e = (primSeq k e) ^ (tameFactorial p e / e)`
  is a compatible family of roots of unity, and every component `ξ_e` is a
  primitive `e`-th root of unity.

## Assembly

Take `M` from `finite_level` and `ξ` from `exists_generator`. By `sAct_mul` and
`sAct_inertia`, `ζ ↦ (t.weight ⟨1, ζ⟩, t.act v ⟨1, ζ⟩)` is multiplicative, so
`⟨1, ζ ^ n⟩` acts by `n`-th powers and iterates. The witnesses are
`τ₀ = ⟨1, ξ⟩`, `τ₁ = ⟨1, ξ ^ M⟩`, `m = M` and `ζ = ξ_M`.

- `ξ_M` is a primitive `M`-th root of unity, and `(M : k) ≠ 0` since `M` is
  prime to `p`. The multiplier formula for `τ₀` is `multiplier_of_mul_eq`.
- `(ξ ^ M)_M = 1`, so `finite_level` gives `t.act v τ₁ = id`, and, through the
  powers, `(t.act v τ₀)^[M] = id` and `t.weight τ₀ ^ M = 1`.
- Generation: for `τ = ⟨1, ζ'⟩`, write `ζ'_M = ξ_M ^ c`. The family
  `ε = ζ' · (ξ ^ c)⁻¹` has `ε_M = 1`, so `t.act v τ` is
  `(t.act v τ₀)^[c] ∘ t.act v ⟨1, ε⟩ = (t.act v τ₀)^[c]`. For `s · M = n`
  both multipliers are given by `multiplier_of_mul_eq`:
  `ζ'_M ^ n = (ξ_M ^ n) ^ c`.
- Detection: let `s` have denominator `e` prime to `p`, and let the
  multiplier of `τ₁` at `s` be `1`, that is `ξ_e ^ (M · num s) = 1`. Since `ξ_e` is
  primitive of order `e` and `num s` is prime to `e`, `e ∣ M`, so `s · M` is an
  integer.
- Frobenius: put `φ = frobeniusOperator k = ⟨Frob, 1⟩`. The operator
  `⟨Frob, ξ ^ q⟩` is both the composite of `φ` and `τ₀` (its components are
  `Frob(ξ_e) = ξ_e ^ q`) and the composite of `⟨1, ξ ^ q⟩` and `φ`.
  `sAct_mul` applied twice gives
  `t.frobenius φ ∘ t.act v τ₀ = t.act v ⟨1, ξ ^ q⟩ ∘ t.frobenius φ` and
  `t.weight φ * t.weight τ₀ = t.weight ⟨1, ξ ^ q⟩ * t.weight φ`. Here
  `t.act v ⟨1, ξ ^ q⟩ = (t.act v τ₀)^[q]` and
  `t.weight ⟨1, ξ ^ q⟩ = t.weight τ₀ ^ q`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
