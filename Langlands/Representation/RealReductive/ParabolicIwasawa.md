# The decomposition `G = K Z_G(A) N_q` of a parabolic pair

The module `Langlands.Representation.RealReductive.ParabolicIwasawa` works with a linear real
reductive group `R : RealReductiveGroup 𝔸 G` and a parabolic pair `P : ParabolicPair R`, inside
the unit group `𝔸ˣ`, with the notation of the module `ParabolicContraction`:

- `q = exp H₀ = P.regularUnit`, where `H₀ = P.regular` is the regular element of `𝔞`;
- `Z_G(A) = P.leviUnits`, the image in `𝔸ˣ` of the centralizer `P.leviSubgroup` of `𝔞`;
- `N_q = P.contractUnits`, the elements `u` of the image of `G` with `q⁻ᵐ u qᵐ → 1`;
- `Z_G(A) N_q = P.parabolicUnits`, a closed subgroup.

`K` denotes the image `R.compactToUnits.range` of the maximal compact subgroup, `𝔤 =
R.lieAlgebra`, `𝔨 = R.compactLieAlgebra`, `𝔩 = P.leviLie = Z_𝔤(𝔞)` (module `ParabolicLanglands`)
and `B = involutionTraceForm R.dagger`, the positive definite trace form. As in the modules it
imports, `moduleNormedRing`, `moduleNormedAlgebra`, `moduleNormedRing_completeSpace` (priority 50)
and `LieRing.ofAssociativeRing` are local instances; no statement depends on these choices.

## Definitions

- `leviPLie`: `𝔩 ∩ 𝔭`, the `X ∈ 𝔩` with `X† = X`.
- `contractLie`: `𝔤 ∩ contractionSpace q`, the `X ∈ 𝔤` with `q⁻ᵐ X qᵐ → 0`.
- `compactComplement`: `V = contractLie + leviPLie`.

## Results

- `RealReductiveGroup.mem_compactLieAlgebra_of_dagger_eq_neg`,
  `RealReductiveGroup.dagger_eq_neg_of_mem_compactLieAlgebra`: `𝔨` is the set of `X ∈ 𝔤` with
  `X† = -X` (both directions, from `compactLieAlgebra_eq_map_realKAlgebra`);
  `RealReductiveGroup.compactLieAlgebra_le_lieAlgebra`: `𝔨 ⊆ 𝔤`.
- `commute_regularUnit_of_mem_leviLie`: `q` commutes with every element of `𝔩`.
- `compactComplement_le_lieAlgebra`: `V ⊆ 𝔤`.
- `coe_mem_compactComplement_sup`: `𝔤 ⊆ V + 𝔨`.
- `disjoint_compactComplement`: `V ∩ 𝔨 = 0`.
- `compactComplement_le_lieSubmodule`: `exp (t X) ∈ Z_G(A) N_q` for `X ∈ V` and all real `t`,
  that is `V` lies in the Lie algebra `lieSubmodule` of the closed group `Z_G(A) N_q`.
- `exists_parabolicUnits_mul_compact`: every `g` in the image of `G` is `s k` with
  `s ∈ Z_G(A) N_q` and `k ∈ K`.
- `exists_compact_mul_parabolicUnits`: every `g` in the image of `G` is `k s` with `k ∈ K` and
  `s ∈ Z_G(A) N_q`.
- `inv_mul_mem_leviUnits_of_mul_eq_mul`: if `k s = k' s'` with `k, k' ∈ K` and
  `s, s' ∈ Z_G(A) N_q`, then `k'⁻¹ k ∈ Z_G(A)`.

## Proofs

**`𝔤 ⊆ V + 𝔨`.** By `iwasawaNilpotentSpace_sup_zero_sup_dagger_eq_top`, applied to `H₀` (which is
`†`-fixed, so lies in `𝔭`), every `X ∈ 𝔤` is `A + Z + Y†` with `A, Y` in the sum `𝔫` of the
positive eigenspaces of `ad H₀` and `[H₀, Z] = 0`. Elements of `𝔫` are contracting
(`contractionSpace_comap_lieAlgebra`), and `Z ∈ 𝔩` by `regular_spec` (the centralizer of `H₀` in
`𝔤` centralizes `𝔞`). Then
`X = (A + Y + ½(Z + Z†)) + (½(Z - Z†) + (Y† - Y))`, where the first bracket lies in `V`
(`½(Z + Z†) ∈ 𝔩 ∩ 𝔭` since `𝔩` is `†`-stable, `dagger_mem_leviLie`) and the second is skew, hence
in `𝔨`.

**`V ∩ 𝔨 = 0`.** Let `v = w + e ∈ 𝔨` with `w ∈ contractLie` and `e ∈ 𝔩 ∩ 𝔭`. Since `B(x†, y) =
B(x, y†)` (`involutionTraceForm_dagger`), `v† = -v` and `e† = e` give `B(v, e) = -B(v, e)`, so
`B(v, e) = 0`. A contracting vector is `B`-orthogonal to everything commuting with `q`
(`involutionTraceForm_eq_zero_of_commute`, using `q† = q`), and `e` commutes with `q`; hence
`B(w, e) = 0`, so `B(e, e) = 0` and `e = 0` by positivity (`eq_zero_of_involutionTraceForm_self`).
Then `w = v` is skew, and `B(w, w†) = 0` for contracting `w`
(`involutionTraceForm_eq_zero_of_contraction`) becomes `-B(w, w) = 0`, so `w = 0`.

**`V` lies in the Lie algebra of `Z_G(A) N_q`.** For `X ∈ contractLie`, `exp (t X) ∈ N_q` by
`expUnit_mem_contractUnits`; for `X ∈ leviPLie`, `exp (t X) ∈ Z_G(A)` by `expUnit_mem_leviUnits`
(module `ParabolicContraction`).

**`G = Z_G(A) N_q K`.** With `V + 𝔨 = 𝔤`, `V ∩ 𝔨 = 0`, `V, 𝔨 ⊆ 𝔤`, the local product theorem
`IsExpLieAlgebra.exists_exp_mul_exp` (module `ProductDecomposition`) for the exponential Lie
algebra `R.isExpLieAlgebra` gives an open neighbourhood `O` of `1` in `𝔸` and maps `α`, `β` with
`g = exp (α g) exp (β g)`, `α g ∈ V`, `β g ∈ 𝔨` for every `g` in the image of `G` lying in `O`;
`exp (α g) ∈ Z_G(A) N_q` and `exp (β g) ∈ K` by `isExpLieAlgebra_of_isClosed` for these two closed
subgroups. Let `C ⊆ G` be the preimage of the set of products `s k`. It is closed, because
`Z_G(A) N_q` is closed and `K` compact (`IsClosed.mul_right_of_isCompact`), and open, because
near `x = s k` the element `s⁻¹ x' k⁻¹` lies in `O` and so is again such a product. For
`X ∈ 𝔤`, the preimage of `C` under the continuous map `t ↦ exp (t X)` is clopen in `ℝ` and
contains `0`, so `exp X ∈ C`. Finally `cartanDecomposition` writes `x⁻¹ = k exp X` with
`k ∈ K` and `X ∈ 𝔭`, so `x = exp (-X) k⁻¹ ∈ C`. This follows the proof of
`exists_iwasawaAN_mul_compact` in the module `IwasawaProduct`, with `V` in place of `𝔞 ⊕ 𝔫`.

**`G = K Z_G(A) N_q`.** Apply the previous result to `g⁻¹` and invert.

**Uniqueness up to `Z_G(A)`.** From `k s = k' s'`, `k'⁻¹ k = s' s⁻¹` lies in `K` and in
`Z_G(A) N_q`, hence in `Z_G(A)` by `mem_leviUnits_of_mem_compact` (module
`ParabolicContraction`).

## Source and provenance

The decomposition `G = K M A N` for a parabolic subgroup `MAN` underlies the compact picture of
induced representations in Knapp, *Representation Theory of Semisimple Groups: An Overview Based
on Examples* (Princeton, 1986), Ch. VII, §1; there it follows from the Iwasawa decomposition.
This module proves the corresponding decomposition for the group `Z_G(A) N_q` directly, by the
derived argument above: the infinitesimal decomposition `𝔤 = V ⊕ 𝔨`, a local product
decomposition, a clopen argument along one-parameter subgroups, and the Cartan decomposition.
