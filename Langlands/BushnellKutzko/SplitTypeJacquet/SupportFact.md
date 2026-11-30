# The support of the intertwining of a separated split type

Module `Langlands.BushnellKutzko.SplitTypeJacquet.SupportFact`. Notation as in
`CutIdempotent`: `𝓛` is a chain over `𝒪[F]` normalized by `Eˣ`, with order `𝔄`, cuspidal layer
data `a` on its relative chain of period `e`, and `ε = cutF j` the projection onto the layers
before the cut `j`. For an idempotent `ε`, `upperGroup ε`, `leviGroup ε` and `lowerGroup ε`
are the units `1 + ε x (1 - ε)`, the units commuting with `ε`, and the units
`1 + (1 - ε) x ε`.

## Groups of an idempotent

- `eq_one_of_mem_upperGroup_of_mem_leviGroup`: the upper group meets the Levi group trivially.
- `leviGroup_one_sub`: the Levi groups of `ε` and `1 - ε` coincide.
- `eq_one_of_mem_lowerGroup_eq_mul`: an element of the lower group that is a product of a Levi
  element and an upper element is trivial.

## Coordinates

- `coordBasis_mem_lattice_zero`: the adapted basis vectors lie in `L_0`.
  `entry_integral_of_preserves`: a matrix whose action in the adapted basis preserves `L_0` has
  integral entries.
- `coarseM_mul_diagonal`: a block diagonal matrix for a coarse two-block decomposition
  commutes with the diagonal indicator of one block.
- `centralizerToAut_symm_mem_Kint`: an `E`-linear automorphism that preserves `L_0` together
  with its inverse has coordinate matrix in `GL_{m+1}(𝒪[E])`.
- `cutIndicator_eq_coarse`: the layers before `j` are the coordinates of coarse block value
  `1` for the cut `e - j` of the reversed block order used by `layerEquivV`.
  `relativeEndUnits_centralizerToAut_mem_leviGroup`: the automorphism of a coarse block
  diagonal matrix for that cut lies in `leviGroup (cutF j)`.
- `stdType_intertwines_of_inflation`: an operator `T` with `IsIntertwinerAt a.inflation b T`
  for an `E`-linear automorphism `b`, transported by `centralizerTensorEquiv`, satisfies the
  intertwining identity of `stdType` at the inverse of the coordinate matrix of `b`.

## The contraction and the support statement

- `unifUnitE` is the chosen uniformizer of `E` as a unit; `subfieldUnits_comm_cutF`: the
  action of `Eˣ` commutes with `cutF j`. `zetaE j` is the automorphism `ζ_E = ϖ_E ε + (1 - ε)`
  (`cutUnit`). `preserves_of_mem_unitFiltration`: elements of `U(𝔄)` preserve `L_0`.
- `mem_of_mem_selfIntertwining`: let `j < e`, and suppose `a.factorClass i ≠ a.factorClass i'`
  whenever `i < j ≤ i'`. Let `J ≤ U(𝔄)` be a subgroup containing the image of `U(𝔅)` and such
  that every element of `J` is a product `u m l` of elements of `J` in the upper, Levi and
  lower groups of `ε`. Let `ρ` be a representation of `J` such that every element of
  `representationSelfIntertwining ρ` lies in `J b J` for an `E`-linear automorphism `b` that
  intertwines `a.inflation` with itself. If `y ∈ upperGroup ε` intertwines `ρ` and
  `ζ_E y ζ_E⁻¹ ∈ J`, then `y ∈ J`.

Proof of the last statement. Put `Y = ζ_E y ζ_E⁻¹ - 1`, an element of `𝔄` with `Y ε = 0` and
`ε Y = Y`. Then `y - 1 = ϖ_E⁻¹ Y` (`cutUnit_inv_conj_upper`), which preserves `L_0` by
`inv_smul_corner_mem`; so `y` and `y⁻¹ = 1 - (y - 1)` preserve `L_0`. Write `y = j₁ b j₂`.
Then `b` and `b⁻¹` preserve `L_0`, and the coordinate matrix of `b` lies in `GL_{m+1}(𝒪[E])`.
By `stdType_intertwines_of_inflation` and `mem_J0_coarse_of_intertwines` of the module
`SupportFinite`, the separation of labels puts this matrix in the coarse block triangular
integral group of the cut. `coarse_decomposition` writes it as `l d u` with `l`, `u` in the
block triangular integral group of the fine shape, whose automorphisms are in `U(𝔅)`, hence
in `J`, and `d` coarse block diagonal, whose automorphism lies in the Levi group of `ε`. So
`y ∈ J d J` with `y` in the upper group and `d` in the Levi group, and
`mem_of_mem_doubleCoset` of the module `HeckeSupport` gives `d ∈ J`, hence `y ∈ J`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), proof of (8.3.10), printed pp. 294–295 (PDF pp. 306–307). There an element `x` of the
support, in the opposite unipotent group `U'^- = 1 + N^-`, intertwines the type and, by
(5.3.2), lies in `J' y J'` with `y ∈ Bˣ` intertwining the finite factor `σ'`. The book chooses
the maximal order `𝔅_M ⊇ 𝔅'` displayed on p. 295, lets `𝔄_M` be the hereditary order of the
same lattice chain, and obtains `x ∈ 1 + (ϖ_E⁻¹ ℌ¹(β, 𝔄') ∩ N^-) ⊆ U(𝔄_M)` from
`𝔄' ∩ N^- ⊆ ϖ_E 𝔄_M`: the inverse uniformizer is what puts the enlarged opposite corner into
the unit group. Hence `y ∈ U(𝔄_M) ∩ Bˣ = U(𝔅_M)`, and (8.3.7), printed p. 292 (PDF p. 304),
irreducibility of an induced representation for a two-block order obtained after grouping
equal factors, places `y` in `U(𝔅')`. The proof above differs: the element is in the upper
group of the cut, and the division by `ϖ_E` is the analogous upper-corner estimate at `L_0`
(`inv_smul_corner_mem`); the chain is the given one, the hypothesis is the separation of the
cuspidal labels across the cut, and the finite step is the Mackey support bound of
`SupportFinite`; the conclusion is obtained from an Iwahori factorization of `J` instead of
the properties of `H¹`. These changes are internal to the Library.
