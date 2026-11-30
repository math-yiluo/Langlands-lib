# Intertwining and group structure of a simple type of kind (a)

The module `Langlands.BushnellKutzko.SimpleTypeDataIntertwining` collects, in one theorem
`simpleTypeData_intertwining`, the facts about a simple type of kind (a) in `Aut_F(V)` that
are used for the intertwining double cosets of `B_β^×`. It also proves the small lemma
`mem_representationSelfIntertwining_comp_inclusion`.

## Statements

`mem_representationSelfIntertwining_comp_inclusion`: for subgroups `K ≤ J` of a group, a
complex representation `ρ` of `J` and an element `y` of the group,
`y ∈ representationSelfIntertwining ρ` implies
`y ∈ representationSelfIntertwining (ρ.comp (Subgroup.inclusion h))`. A nonzero intertwiner of
`ρ` at `y` stays one for the restriction, with the same underlying linear map.

`simpleTypeData_intertwining`: let `F` be a nonarchimedean local field, `V` an `F`-vector
space, and `ρ` a complex representation of a subgroup `J` of `Aut_F(V)` with
`IsSimpleTypeData ψF S q e ρ` (BK93 (5.5.10)(a)). Write `E = F[β]` (`elementAlgebra S.b`),
`𝓛_E` for the `𝔬_E`-lattice chain of `𝔅_β`, `k_E` for the residue field of `𝔬_E` and
`U = U(𝔅_β) = relativeUnitFiltration S.chain S.b 0`. Then `S` is simple, `S.r = 0`,
`e = 𝓛_E.period`, and there are `f, d`, a representation `σ₀` of `GL_f(k_E)` on `Fin d → ℂ`
that is irreducible and cuspidal, bases `b i` of the layers of `𝓛_E` and a layer reduction
`φ : U → GL_f(k_E)^e` along them, such that, with `τ = (σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ`
(`(tensorPowerRepresentation σ₀ e).comp φ`):

1. `J = simpleJ S.chain S.n S.b q.tail`, the group `J(β, 𝔄)`;
2. an element `c` of `B_β^× = centralizerUnitGroup S.b` intertwines `ρ` if and only if it
   intertwines `τ`;
3. every `g` intertwining `ρ` is `j c j'` with `j, j' ∈ J` and `c ∈ B_β^×` intertwining `ρ`;
4. every element of `J` is `u x` with `u ∈ U` and `x ∈ U¹(𝔄)`
   (`S.chain.unitFiltration 1`);
5. `U ≤ J`, and `relativeOrderNormalizer S.chain S.b` (the normalizer `𝔎(𝔅_β)` of the chain
   in `B_β^×`) lies in the normalizer of `J`.

The theorem asserts only the existence of `f, d, σ₀, b, φ`; the proof takes those supplied by
the hypothesis `IsSimpleTypeData`.

## Sources

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12): the definition (5.5.10)(a), printed p. 184; Proposition (5.3.2), printed
pp. 176–177, for items 2 and 3; the definition (3.1.14) of `J^m(β, 𝔄)` and Proposition
(3.1.15)(i)–(ii), printed p. 95, for items 4 and 5.

## Proof

The hypothesis provides a `β`-extension `κ` and a representation `σ` of `J(β, 𝔄)`, trivial on
`J¹(β, 𝔄)`, whose restriction to `U` is equivalent to `τ`, with `(J, ρ) ≅ (J(β, 𝔄), κ ⊗ σ)`.
The pair isomorphism gives item 1 and, by `IsPairIsomorphic.selfIntertwining_eq`,
`I_G(ρ) = I_G(κ ⊗ σ)`.

The representation `σ` is irreducible, by the argument of
`simpleTypeData_finrank_intertwiningSpace_le_one`: `φ` is surjective
(`relativeLevelZeroIntertwining`), the tensor power of `σ₀` is irreducible, so `τ` and its
equivalent `σ | U` are irreducible, and then so is `σ`. The Library theorem
`betaExtensionTwist` (BK93 (5.3.2)) then gives

* (i) `I_G(κ ⊗ σ) = J · {y ∈ B_β^× : y intertwines σ | U} · J`, and
* (ii) `dim I_y(κ ⊗ σ) = dim I_y(σ)` for `y ∈ B_β^×`.

By `selfIntertwines_of_equiv`, `σ | U` and `τ` have the same intertwining elements.

Item 2. If `c ∈ B_β^×` intertwines `τ`, then `c = 1 · c · 1` lies in the right side of (i).
Conversely, if `c` intertwines `ρ`, the intertwining space of `κ ⊗ σ` at `c` is nonzero and
finite-dimensional, so by (ii) the one of `σ` is nonzero, and
`mem_representationSelfIntertwining_comp_inclusion` gives a nonzero intertwiner of `σ | U`.

Item 3 is (i), with `c ∈ I_G(ρ)` by item 2.

Item 4 is the Library theorem `exists_relativeUnit_mul_simpleJGroup_one`
(`J(β, 𝔄) = U(𝔅_β) J¹(β, 𝔄)`) together with `J¹(β, 𝔄) ≤ U¹(𝔄)`
(`simpleJGroup_le_unitFiltration`). Item 5 is `relativeUnitFiltration_le_simpleJ` and the
normalizer clause of `simpleStratumGroupProperties` at level `0`.
