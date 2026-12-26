# The torus of a regular point fixes its Lie centralizer

This module collects facts about a regular point `x` of the rational Lie algebra
`𝔤 = Space G` of an affine group scheme `G` over a field `F`. They are used by the proof
of Harish-Chandra's compactness lemma in `CartanCompactnessProof`. Here
`Cartan G x` is the kernel of `ad x` (`Langlands/Endoscopy/LieKernel/Analysis.lean`), and
`torus G x` is the stabilizer of `x` in the rational points of `G`. `Regular G x`
(`RationalLie.RegularTorus`) says, among other things, that the centralizer of `x` in
`G` is represented by a morphism `t : S ⟶ G` from a maximal torus `S`.

## Declarations

- `mem_range_targetMapLinear`: let `t : T ⟶ G` represent the element centralizer of
  `x`. Then every `v` with `⁅x, v⁆ = 0` lies in the image of the differential of `t`.
  The Lie algebra of the centralizer subgroup is the image of that differential
  (`SubgroupFunctor.lie_eq_range`). It contains every vector that commutes with `x`
  (`Lie.mem_elementCentralizerLie_of_lie_eq_zero`).

- `torus_le`: for `v ∈ Cartan G x`, `torus G x ≤ torus G v`. Every rational point
  that fixes `x` also fixes `v`. *Proof.* By the previous item, `v` is the image
  `dt(w)` of a vector `w` of the Lie algebra of `S`. The torus of `x` is the image of
  the rational points of `S` (`CartansProof.torus_eq_range`). Since `S` is
  commutative, its image centralizes every tangent vector `dt(w)`
  (`Lie.range_le_elementCentralizer_target`). Its rational points therefore fix
  `dt(w) = v`. The stabilizer and the element centralizer agree on rational points
  (`stabilizer_eq_elementCentralizer`).

- `mem_normalizer`: if `g • x` and `g⁻¹ • x` both lie in `Cartan G x`, then `g`
  normalizes `torus G x`. *Proof.* Let `t` fix `x`. By `torus_le` applied to
  `g⁻¹ • x`, `t` also fixes `g⁻¹ • x`, so `g t g⁻¹` fixes `x`. Conversely, if
  `g t g⁻¹` fixes `x`, then by `torus_le` applied to `g • x` it also fixes `g • x`.
  Cancelling `g` shows that `t` fixes `x`.

The remaining two results assume that `F` is a nonarchimedean local field.

- `lie_eq_zero` (characteristic zero): the Cartan subalgebra of a regular point is
  abelian, `⁅v, w⁆ = 0` for `v, w ∈ Cartan G x`. By `torus_le`, the torus of `x` fixes
  `v`. Hence `Cartan G x` lies in the Cartan subalgebra of `v`
  (`OrbitMeasuresProof.cartan_le`), and so `w` commutes with `v`
  (`OrbitMeasuresProof.mem_cartan`).

- `exists_finset` (`G` connected reductive): there is a finite set `E` of rational
  points such that every element `g` of the normalizer `N` of `torus G x` has the
  form `g = e t` with `e ∈ E` and `t ∈ torus G x`. The torus has finite index in `N`
  (`CartansProof.finite_weyl`, transported along `CartansProof.torus_eq_range`). So
  the right cosets of `torus G x` in `N` form a finite set. Let `E` be a set of
  representatives `e` of these cosets. If `g ∈ N` lies in the coset of `e`, then
  `g e⁻¹ ∈ torus G x`. Conjugating by `e⁻¹ ∈ N` gives `e⁻¹ g ∈ torus G x`.
