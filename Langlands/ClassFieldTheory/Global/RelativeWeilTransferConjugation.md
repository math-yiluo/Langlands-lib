# The relative Weil transfer under an isomorphism of intermediate fields

Let `M`, `D` and `L` be number fields in one universe, with algebra maps `M → L` and
`D → L`, let `σ : L ≃+* L` be an automorphism and `f : M ≃+* D` an isomorphism with
`σ (a) = f (a)` for `a ∈ M`, both sides read in `L`. This module proves that the idele-class
inclusions and the transfers of relative Weil groups are natural for such a pair.

## Idele-class inclusions

All four results take a compatible pair `e : M ≃+* D`, `f : L ≃+* L`, that is
`f (algebraMap M L a) = algebraMap D L (e a)`.

- `finitePlaceEquiv_under_of_comm`: for a finite place `q` of `L`, transporting the place of
  `D` below `q` along `e` gives the place of `M` below the transport of `q` along `f`.
- `finiteAdeleInclusion_finiteAdeleEquiv_of_comm`,
  `infiniteAdeleMap_infiniteAdeleEquiv_of_comm` and `adeleInclusion_adeleEquiv_of_comm`: the
  finite-adele, infinite-adele and adele inclusions into the adeles of `L` intertwine the
  transports along `e` and `f`.
- `ideleClassInclusion_ideleClassEquiv_of_comm`: the idele-class inclusions `C_M → C_L` and
  `C_D → C_L` intertwine `ideleClassEquiv e` and `ideleClassEquiv f`.

The Library's `ideleClassInclusion_ideleClassEquiv` (module `CohomologyMaps`) is the case
`M = D` with `e` an automorphism. The proofs here follow the same steps: the place
comparison is checked on rings of integers, the adele comparison coordinatewise, and the
idele-class comparison on representatives.

## Transfers

Assume `L/M` and `L/D` Galois, and let `W_{L/M}` and `W_{L/D}` be the relative Weil groups of
the class family `c`.

- `RelativeWeilGroup.ideleTransfer_map_of_bijective`: let `ψ : W_{L/M} →* W_{L/D}` be a
  bijective homomorphism with `ψ (inclusion c M L b) = inclusion c D L (ideleClassEquiv σ b)`
  for every idele class `b` of `L`. Then the transfers to `C_L` satisfy
  `ideleTransfer c D L (ψ y) = ideleClassEquiv σ (ideleTransfer c M L y)`. The images of `C_L` in the two
  groups are the subgroups whose transfers are taken, and `ψ` maps the first onto the
  second. The proof applies the double-coset formula `transfer_comp_eq_prod_of_conj`
  (module `TransferDoubleCoset`) with a single double coset, represented by `1`. It then
  composes with `σ` (`transfer_comp`).
- `RelativeWeilGroup.transfer_map_of_bijective`: under the same hypotheses, together with the
  compatibility of `σ` and `f`, the transfers `W_{L/M} → C_M` and `W_{L/D} → C_D` satisfy
  `transfer c D L (ψ y) = ideleClassEquiv f (transfer c M L y)`. These are the transfers
  themselves; the Library's reciprocity characters use their pointwise inverses. Both sides are characterized by their images
  in `C_L` (`eq_transfer_of_ideleClassInclusion_eq` and `ideleClassInclusion_transfer`). The
  inclusion lemma above and the previous result identify these images.

## Source

Relative Weil groups and their transfers to idele-class groups follow J. Tate, *Number
theoretic background*, in *Automorphic forms, representations and L-functions*, Proc.
Sympos. Pure Math. 33, part 2 (1979), §1. The naturality under an isomorphism of
intermediate fields is proved here from the Library's definitions, using only the
group-theoretic double-coset formula for the transfer.
