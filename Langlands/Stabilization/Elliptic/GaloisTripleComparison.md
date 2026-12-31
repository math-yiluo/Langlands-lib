# Comparing triples over isomorphic extension data

The theorem `galoisEllipticTriple_comparison` isolates finiteness and the two
comparison assertions for existing triples in Kottwitz, *Stable trace formula:
cuspidal tempered terms* (1984), §§7.1–7.6, pp. 629–631. These assertions do
not require the construction of a triple. For finiteness the proof applies
`ExtensionDatum.out_finite` with `UntwistedOutFiniteStatement` and the
algebraicity and reductivity fields of the ambient dual model. For comparison
it uses `DualIsomorphismRealizationStatement` and `InnerRealizationDualStatement`.
Here `Ĥ` denotes the fibre of the extension datum over the identity of the
absolute Galois group. For each triple this is also the dual group of its
matrix L-group, by `dual_eq`.

## Transport of dual models

The field `outer` compares conjugation actions up to inner automorphisms of `Ĥ`.
`DualModel.transport` provides the passage between two matrix L-groups `𝒢₁`, `𝒢₂` of
the same degree with the same dual group. Suppose `𝒢₂` is closed with a continuous homomorphic
section, and each element `p` of `𝒢₁` acts on the dual group as some element `(g, p₂)` of `𝒢₂`
times an element of the dual group. Then a dual model of `H` in `𝒢₁` gives one in `𝒢₂` with the
same torus embeddings. Closedness and the section are supplied directly. Algebraicity,
reductivity and the comparison of embeddings carry over by equality of the dual groups.
In `IsDualEmbedding` the Galois clause asks for an element over each `σ` that acts on
an embedded torus as prescribed. If `(g, σ)` and `h ∈ Ĥ` give the required action,
then `(g h, σ)` belongs to `𝒢₂` since `(h, 1)` belongs to its identity fibre.

## Realization of dual isomorphisms

Let `x` be a dual isomorphism from the datum of `A` to that of `B`. Its conjugation carries
`A.D.group` onto `B.D.group`, so it carries `Ĥ_A` onto `Ĥ_B` (`conj_mem_dual_iff`).
`exists_conj_lift` shows the following. Every element `p` of `A.galoisGroup` acts on `Ĥ_A`,
up to `Ĥ_A`, as `x⁻¹ g x` for some `g` with `(g, p₂)` in `B.galoisGroup`. The proof compares
`p` with a lift `a ∈ A.D.group` of `p₂` through `A.outer`. It then compares the conjugate
`x a x⁻¹ ∈ B.D.group` with `B.galoisGroup` through `B.outer`.

`exists_realizes` transports `A.model` along `DualModel.transport` to the conjugate
`x⁻¹ · B.galoisGroup · x`. This conjugate has dual group `Ĥ_A`, and its closedness and
continuous section come from those of `B.galoisGroup`. Conjugation by `x` then carries it onto
`B.galoisGroup`. `DualIsomorphismRealizationStatement`, applied to the transported model and
`B.model`, yields `e : A.H ≅ B.H` with the required torus compatibility. This is
`A.Realizes B e x`.

## Inner equivalence

`mul_inv_mem_aut` shows that two dual isomorphisms `x`, `x'` between the same data differ by an
automorphism `x' x⁻¹` of the target datum. It lies in `L.dual`, conjugates `B.D.group` to itself,
and moves `s_B` by a central element. The lemma `mul_inv_conj_eq_of_conj` deduces this from `x s_A x⁻¹ = z s_B`
and `x' s_A x'⁻¹ = z' s_B` with `z, z'` central. `torusRealization_of_realizes` reads the torus
clause of `Realizes` as a `TorusRealization` between the dual models. `innerRelated_iff` applies
`InnerRealizationDualStatement`. That statement needs only that `x` and `x'` carry `Ĥ_A` onto
`Ĥ_B`. The two need not conjugate a common L-group. It shows that `e'` is the composite of `e`
with an inner automorphism of `B.H` over `F̄` (`A.InnerRelated B e e'`) exactly when `x' x⁻¹`
acts on `Ĥ_B` as conjugation by an element of `Ĥ_B`. `B.D.outKernel` consists of the elements
of `B.D.aut` that act on `Ĥ_B` in this way. Since `x' x⁻¹` lies in `B.D.aut`, the condition is
membership in `B.D.outKernel`.

## Auxiliary lemmas

The section on conjugation in `GL_n(ℂ) × W` records how conjugation by `(x, 1)` acts on
subgroups in `inl_conj`, `mem_inv_conj_smul`, `conj_mem_of_smul_eq`, `conj_mem_iff_of_smul_eq`,
`conj_mul_inv_smul_eq`. `mem_galoisGroup_one` identifies the fibre over `1` of `galoisGroup`
with `Ĥ`.
