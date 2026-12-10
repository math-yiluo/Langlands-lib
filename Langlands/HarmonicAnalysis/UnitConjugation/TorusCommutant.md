# Commutants of maximal subfields and of power shifts

## Main theorems

- `mem_range_of_forall_commute` (**self-centralization of a maximal subfield**): if `ι : T → B`
  embeds a separable field extension `T / K` in a central simple `K`-algebra `B` with
  `[B : K] = [T : K]²`, every element of `B` commuting with `ι(T)` lies in `ι(T)`.
- `mem_range_of_commute_generator`: the same for an element commuting with the image of one
  generator of `T`.
- `commute_of_commute_powerShift`: on a finite product of finite-dimensional algebras over
  infinite fields, if `Y` and its power shift `(1 + Y)^r - 1` have the same commuting units, every
  element commuting with the power shift commutes with `Y`.

## Proofs

`mem_range_of_forall_commute` is the case `K = E = F` of the Library's
`MaximalSubfieldConjugacyStatement` (module `MaximalSubfieldConjugacyProof`), which identifies the
centralizer of a maximal subfield with the subfield. For `commute_of_commute_powerShift`, let `x` commute with the power shift. Choose
scalars `c_i` outside the finite spectrum of the coordinates of `x` (possible since the fields
are infinite); with the central element `s = (c_i)_i`, `x + s` is a unit commuting with the power
shift, so by hypothesis it commutes with `Y`, and then so does `x = (x + s) - s`.

## Origin

The double centralizer theorem for central simple algebras (a maximal commutative separable
subalgebra is its own centralizer).
