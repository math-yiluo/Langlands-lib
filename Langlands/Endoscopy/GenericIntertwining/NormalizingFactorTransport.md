# Arthur's normalizing factors on conjugate pairs

The module proves that Arthur's normalizing factor attached to the frame weight data of a Levi
subgroup does not change when the pair of parabolic subgroups and the weight data are conjugated
by a lift of a signed permutation.

## Conjugation of subgroups

Let `G` be a group. `conjugateSubgroup y H = y H y⁻¹` (`Aubert.General.conjugateSubgroup`). The
following elementary facts hold.

- `conjugateSubgroup_mul'`: `(a b) H (a b)⁻¹ = a (b H b⁻¹) a⁻¹`.
- `conjugateSubgroup_inv_conjugateSubgroup`: `y⁻¹ (y H y⁻¹) y = H`.
- `conjugateSubgroup_injective`: conjugation by `y` is injective on subgroups.
- `conjugateSubgroup_le_conjugateSubgroup_iff`: `y A y⁻¹ ≤ y B y⁻¹ ↔ A ≤ B`.
- `conjugateSubgroup_inf`: `y (A ⊓ B) y⁻¹ = y A y⁻¹ ⊓ y B y⁻¹`.
- `conjugateSubgroup_eq_of_forall h`: if `g ∈ A ↔ y g y⁻¹ ∈ B` for all `g`, then `y A y⁻¹ = B`.

Let `G` also be a topological group and `std` a family of standard parabolic decompositions.

- `mem_levisContaining_conjugateSubgroup`: if `L` is a Levi subgroup containing `M`
  (`levisContaining std M`), then `y L y⁻¹` is a Levi subgroup containing `y M y⁻¹`.
- `isRootLevi_conjugateSubgroup`, `isRootLevi_conjugateSubgroup_iff`: `L` is a root Levi
  subgroup of `M` (`IsRootLevi std M L`: a Levi subgroup properly containing `M` and minimal with
  this property) if and only if `y L y⁻¹` is a root Levi subgroup of `y M y⁻¹`.
- `bijOn_separatingLevis`: if `y M y⁻¹ = M₁`, `y Q.P y⁻¹ = Q₁.P` and `y Q'.P y⁻¹ = Q₁'.P`, then
  `L ↦ y L y⁻¹` maps the root Levi subgroups `L` of `M` separating `Q` and `Q'`
  (`Q.P ⊓ L ≠ Q'.P ⊓ L`) bijectively onto those of `M₁` separating `Q₁` and `Q₁'`.

## Main result

`normalizingFactor_frameWeightData_transport`. Let `A` be a faithful Tits frame of kind `k` and
rank `n`, `a` a signed permutation valid for `k`, and `x : Lift D E` a lift whose representative
reads as the Tits matrix of `a` (`A.read x.rep = matrix k K a`). Let `M̂, M̂'` be dual Levi
data such that `a` maps the split central cocharacters of `M̂` onto those of `M̂'`. Let `x` carry
`Q, Q'` (Levi factor `D.M`) to `Q₁, Q₁'` (Levi factor `E.M`). Then Arthur's normalizing factor
`normalizingFactor std D.M C (frameWeightData A M̂ wt pair cont) s Q Q'` equals the normalizing
factor at `(Q₁, Q₁')` of the transported data: weights `i ↦ a(wt i)` and pairs
`β ↦ pair((weightTransport a)⁻¹ β)`.

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3. The normalizing factor
`r_{P'|P}(π_λ)` is a product, over the roots separating `P` and `P'`, of ratios of `L`- and
`ε`-factors. A Weyl element `w` maps the roots separating `P` and `P'` to those separating `wP`
and `wP'`, so `r_{wP'|wP}(wπ_λ) = r_{P'|P}(π_λ)`. In the Library the roots are indexed by the
root Levi subgroups separating the two parabolic subgroups, and the factor at each root by the
weights of the block of `M̂` it cuts out (`rootFactorProduct`, `leviFactor`).

## Proof

The representative `x̃ = x.rep` satisfies `x̃ D.M x̃⁻¹ = E.M`, `x̃ Q.P x̃⁻¹ = Q₁.P` and
`x̃ Q'.P x̃⁻¹ = Q₁'.P` (`conjugateSubgroup_eq_of_forall` with `x.carries`, `h.parabolic`,
`h'.parabolic`). The normalizing factor is a finite product over `separatingLevis std D.M Q Q'`
(`normalizingFactor`, `rootFactorProduct`). Reindex it along the bijection
`L ↦ x̃ L x̃⁻¹` of `bijOn_separatingLevis` (`finprod_mem_eq_of_bijOn`). For each `L` the
factor is a product over the frame weights of `Q.P ⊓ L`. The frame weights of
`x̃ (Q.P ⊓ L) x̃⁻¹ = Q₁.P ⊓ x̃ L x̃⁻¹` are the images of those of `Q.P ⊓ L` under
`weightTransport a` (the first part of `frameWeightTransport`). The product over this image
(`Finset.prod_map`) matches term by term, since
`blockExponent (a ∘ wt) (weightTransport a β) s = blockExponent wt β s`
(`blockExponent_weightTransport`, by `Signed.inverse_act_act`) and the pair at `weightTransport a β` is `pair β`.
