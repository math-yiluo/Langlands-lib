# Lattice coordinates for the splitting along a simply connected derived cover

Module `Langlands.Endoscopy.Weighted.DiagramLieCoverLattice` contains the purely
root-datum part of the proof of `Langlands.Endoscopy.Weighted.DiagramLieCoverStatement`
(module `Langlands.Endoscopy.Weighted.DiagramLieCover`): every assertion of that statement
about toral coordinates, regularity, Weyl orbits and Galois invariance is reduced here to
linear algebra on cocharacter lattices. Nothing in this module involves group schemes. All
declarations are in the namespace `Langlands.Endoscopy.Weighted.DiagramLieCoverLattice`.

The mathematical content is the standard splitting of a reductive root datum, after
tensoring with a field `K` of characteristic zero, into the part spanned by the coroots and
the central part annihilated by the roots (Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.3, uses it for the Lie algebra of the simply connected cover of the
derived group and the connected centre).

## Toral points as cocharacters (section `Toral`, any based datum `D`)

A toral point `X : ToralPoint D K` is a `ℤ`-linear map from characters to `K`, and
`diagramToralPoint D K` sends `c ⊗ y ∈ K ⊗ Y` to `χ ↦ c⟨χ, y⟩` (`toral_tmul`).

- `toral_bijective`: `diagramToralPoint D K` is bijective. The proof takes a basis of the
  character lattice, the dual basis of the cocharacter lattice through the perfect pairing,
  and identifies the map with the composite of the coordinate equivalence of `K ⊗ Y` and
  `Basis.constr`.
- `eq_zero_of_root`: if the roots span `ℚ ⊗ X`, a toral point vanishing on every root is
  zero (its `ℚ`-linear extension kills a spanning set).
- `eq_zero_of_orbit`: a point in the Weyl orbit of `0` is `0`.
- `weylPoint_toral`, `comp_toral`, `changePoint_toral`: the Weyl action `weylPoint` and the
  change `changePoint b s` (an automorphism of the datum together with an additive map
  `s : K → K`) become, on `K ⊗ Y`, the base change of the inverse coweight map
  `b.coweightEquiv.symm` followed by `s ⊗ id`; the latter composite is the map `chg b s`.
- `toral_central_root`: a toral point coming from `K ⊗ centralLattice D` vanishes on every
  root.
- `orbit_iff`: two toral points have the same full Weyl orbit exactly when a Weyl element
  carries one cocharacter vector to the other (from `toralOrbit_eq_iff` and
  `leviWeyl_univ`).

Sections `Aut` and `BaseChange` hold small identities: the coweight map of `1` and of a
reflection (`one_cw_symm`, `reflection_cw_symm`), and commutation of base changes and of
`rTensor` with base change (`baseChange_comm`, `rTensor_baseChange`).

## The pair of a cover datum `A` and a datum `G` (section `Pair`)

Fix a lattice map `e : Y_A → Y_G` and a bijection `j` of the index sets with
`hroots : ⟨α_{j i}, e y⟩ = ⟨α_i, y⟩` and `hcoroots : e(α_i^∨) = α_{j i}^∨`, which are the
conditions of `IsDiagramLieCover` written with `root'`. The toral point
`lie e x y = diagramToralPoint (e_K x) + diagramToralPoint (y)` is `diagramLiePoint`
unfolded, and `psi e : (K ⊗ Y_A) × (K ⊗ centralLattice G) → K ⊗ Y_G` is the corresponding
`K`-linear map (`lie_eq`).

- `lie_root`: on the root `α_{j i}`, `lie e x y` takes the value of `x` on `α_i`; the
  central summand contributes nothing.
- `psi_bijective` (assuming the roots of `A` span `ℚ ⊗ X_A`): injectivity follows from
  `lie_root` and `eq_zero_of_root` for the first coordinate and injectivity of the base
  change of the inclusion of the central lattice for the second. Surjectivity uses the
  Weyl-group norm `N` of `G`'s coroot representation: for every `y ∈ Y_G` with
  `n = |W|`, `n•y − N y` lies in the coroot lattice, which is contained in the range of `e`
  by `hcoroots` (`coroot_le_range`), and `N y` lies in the central lattice
  (`DiagramCentersProof.sub_norm_mem_coroot`, `DiagramCentersProof.norm_mem_central`).
  Dividing by `n` in `K` gives a preimage of `1 ⊗ y`.
- `coreflection_e`, `weyl_to_A`, `weyl_to_G`: `e` intertwines the coreflections along
  `j`, hence every Weyl element of one datum has a partner in the other with
  `w⁻¹(e y) = e(u⁻¹ y)` (induction over generators of the Weyl group).
- `weyl_central_K`: the Weyl group fixes the central summand pointwise
  (`DiagramActionsProof.weyl_central`).
- `orbit_lie`: `lie e x y` and `lie e x' y'` have the same Weyl orbit iff `x` and `x'` do
  and `y = y'`. Translate along `weyl_to_A`/`weyl_to_G` and `weyl_central_K`, then apply
  injectivity of `psi`.
- `regular_lie`: `lie e x y` is regular iff `diagramToralPoint A K x` is (by `lie_root`
  and bijectivity of `j`).
- `cenChg`, `chg_central`, `chg_e`, `change_lie`: when `e` intertwines automorphisms `a` of
  `A` and `b` of `G` on cocharacters (the hypothesis `hstar`), the change by `(b, s)` of
  `lie e x y` is `lie e (chg a s x) (cenChg b s y)`, where `cenChg` is the change on the
  central summand through `diagramCenterAction`.
- `lie_zero`, `lie_surjective`: every toral point of `G` is some `lie e x y`.
- `fixedBy_lie`: the orbit of `lie e x y` is fixed by `(b, s)` iff the orbit of `x` is
  fixed by `(a, s)` and the orbit of the central point `y` is fixed by `(b, s)`. Both
  directions combine `change_lie`, `orbit_lie` and `lie_surjective`; a point in the orbit
  of the central point `lie e 0 y` has first coordinate in the orbit of `0`, hence equal to
  `0` (`eq_zero_of_orbit`).
