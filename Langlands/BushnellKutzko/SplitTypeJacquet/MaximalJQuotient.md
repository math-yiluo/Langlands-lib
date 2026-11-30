# Finite quotient of J for a maximal centralizer order

Module `Langlands.BushnellKutzko.SplitTypeJacquet.MaximalJQuotient`.

## Setting

`E/F` is a finite extension of nonarchimedean local fields acting on the `F`-space `V`,
`φ : subfieldIntegers F E ≃+* 𝒪[E]` is a ring isomorphism compatible with the inclusions into
`E`, and `β ∈ E` generates `E` over `F` and acts on `V` as the endomorphism `b`. For a lattice
chain `D` over `𝒪[F]` normalized by `Eˣ`, `centralizerChain φ hφ D hD` is the same chain
regarded over `𝒪[E]`.

## Relative units

- `centralizerUnitEquiv i` is the group isomorphism from the `i`-th unit filtration subgroup of
  `centralizerChain φ hφ D hD` onto `relativeUnitFiltration D b i`, the `i`-th unit subgroup of
  the centralizer order inside `Aut_F(V)`. `coe_centralizerUnitEquiv`: it is restriction of
  scalars, `g ↦ relativeEndUnits E g`.
- `relativeEndUnits_mem_relativeUnitFiltration`: an `E`-linear automorphism `g` lies in the
  `i`-th unit subgroup of the centralizer chain if and only if its restriction of scalars lies
  in `relativeUnitFiltration D b i`.

## Reduction of J

Let `M` be a stratum whose chain is normalized by `Eˣ`, with `M.b` the action of `β`, and suppose
that the centralizer chain `C` of `M.chain` has period one. Let `L` be a chain over `𝒪[E]` with
`C.lattice 0 = L.lattice 0`, with bases `c i` of its layers over the residue field `𝓀[E]`,
a uniformizer `ϖ` and an enumeration `ν` of the layer basis vectors by `Fin (m + 1)`.

- `maximalRelativeReduction : U(𝔅_M) →* GL_{m+1}(𝓀[E])` is `maximalReduction` in these
  coordinates, composed with the inverse of `centralizerUnitEquiv`. `maximalRelativeReduction_ker`:
  its kernel is `U¹(𝔅_M)`.

Assume moreover that `M` is simple with `M.r = 0`, and let `q` be a defining sequence choice.
Write `J = J(β, 𝔄_M)` and `J¹ = J¹(β, 𝔄_M)`.

- `maximalJReduction : J →* GL_{m+1}(𝓀[E])` extends `maximalRelativeReduction` to
  `J = U(𝔅_M) J¹` (`simpleJ_eq_sup`) by sending `J¹` to the identity (`extendProductHom`). This
  is possible because `U(𝔅_M) ∩ J¹ = U¹(𝔅_M)` (`simpleJOne_subgroupOf_relativeUnits`).
- `maximalJReduction_apply_relativeUnits` and `maximalJReduction_apply_simpleJOne` give its
  values on the two factors.
- `maximalJReduction_surjective`: it is surjective. `maximalJReduction_ker`: its kernel is `J¹`.
- `maximalJReduction_conjugate`: a second fine chain `L'` with the same zeroth lattice, with its
  own layer bases and enumeration, gives a reduction conjugate to the first by a fixed element
  `t` of `GL_{m+1}(𝓀[E])`. The proof evaluates on the two factors of `J = U(𝔅_M) J¹` and uses
  `maximalReduction_conjugate`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). The product `J(β, 𝔄) = U(𝔅_β) J¹(β, 𝔄)` and the resulting identification
`J/J¹ ≅ U(𝔅_β)/U¹(𝔅_β)` are in (3.1.14)–(3.1.15), printed p. 95 (PDF p. 107). For a maximal
`𝔬_E`-order `𝔅_M` this quotient is the general linear group `GL(R, k_E)` over the residue
field of `E` (proof of (8.3.3), printed p. 292, PDF p. 304). The explicit matrix coordinates through a
basis adapted to a finer chain are a derived presentation of that quotient, used for the
comparison of orders in the proof of (8.3.5), printed p. 296 (PDF p. 308).
