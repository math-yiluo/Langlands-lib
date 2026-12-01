# Galois covers attached to open subgroups of the étale fundamental group

Let `Y` be a connected scheme, `Ω` a separably closed field and `t : Spec Ω ⟶ Y` a geometric
point. The finite étale `Y`-schemes form a Galois category with fibre functor `fiber t`, and the
étale fundamental group `π₁(Y, t)` is `Aut (fiber t)` with the topology of Mathlib's Galois
category theory (`CategoryTheory/Galois/Topology.lean`). The module produces, for an open
subgroup `H` of `π₁(Y, t)`, a Galois cover of `Y` whose deck group is a quotient of `π₁(Y, t)` by
a normal subgroup contained in `H`, in the form used by weil-conjectures
(`AlgebraicGeometry.Scheme.GaloisCover`).

## Definitions

- `autGaloisHom t X`: for a pointed Galois object `X = (A, a)`, the homomorphism
  `π₁(Y, t) → Aut A`, `g ↦ AutGalois.π X (autMulEquivAutGalois g⁻¹)`. Mathlib's
  `autMulEquivAutGalois` identifies `Aut (fiber t)` with the multiplicative opposite of the limit
  `AutGalois` of the groups `Aut A`, which is why the inverse appears. `fiber_map_autGaloisHom_inv`: `(autGaloisHom t X g)⁻¹`
  maps `a` to `g • a`.
- `autULiftHom A q`: the endomorphism of `A` given by `q ∈ ULift (Aut A)`; `autULiftHom_one` and
  `autULiftHom_mul` hold by `rfl`.
- `existsUnique_fiber_map_ulift`: for `A` Galois and points `x, y` of its fibre, a unique
  `q ∈ ULift (Aut A)` maps `x` to `y` (Mathlib's `evaluation_aut_bijective_of_isGalois`).
- `galoisCoverOfGalois t X`: the Galois cover of `Y` with total space `A` and group
  `ULift (Aut A)` acting through `autULiftHom`. It is surjective because its fibre is nonempty
  (weil-conjectures' `surjective_of_nonempty_fiber`), and the decomposition of `A ×_Y A` follows
  from `existsUnique_fiber_map_ulift` (weil-conjectures' `isIso_sigmaDesc_of_existsUnique`).

## Main result

**`exists_galoisCover_of_isOpen`.** For an open subgroup `H` of `π₁(Y, t)` there are a finite
group `P`, a Galois cover `c` of `Y` with group `P`, a surjective homomorphism
`φ : π₁(Y, t) → P` with `ker φ ≤ H`, and a point `x` of the fibre of `c` at `t` with
`(g • x) = x ≫ (φ g)⁻¹` (as morphisms `Spec Ω ⟶ P`) for every `g`.

Proof. The stabilizers of points of Galois objects form a basis of neighbourhoods of `1` in
`π₁(Y, t)` (Mathlib's `nhds_one_has_basis_stabilizers`); since `H` is a neighbourhood of `1`, it
contains the stabilizer of the point `a` of some pointed Galois object `X = (A, a)`. Take
`P = Aut A`, `c = galoisCoverOfGalois t X`, `φ = autGaloisHom t X` and `x = a`.

- `φ` is surjective: for `q ∈ Aut A`, transitivity of `π₁(Y, t)` on the fibre of the connected
  object `A` gives `g` with `g • a = q⁻¹ a`; then `(φ g)⁻¹` and `q⁻¹` agree at `a`, hence are equal
  (`evaluation_aut_injective_of_isConnected`).
- `ker φ ≤ H`: if `φ g = 1` then `g • a = a` by `fiber_map_autGaloisHom_inv`, so `g` is in the
  stabilizer of `a`.
- The formula for `g • x` is `fiber_map_autGaloisHom_inv` read on the underlying morphisms
  (`fiber_map_left`).

## Implementation notes

The file sets `backward.isDefEq.respectTransparency false`. The automorphism given by an
element of `ULift (Aut A)` is the separate definition `autULiftHom`, so that the group-action
fields of `galoisCoverOfGalois` hold by `rfl`.
