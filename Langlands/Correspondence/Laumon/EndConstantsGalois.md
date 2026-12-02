# The Galois group of the constants of the separable generic closure

The module `Langlands.Correspondence.Laumon.EndConstantsGalois` studies the restriction of
automorphisms of the separable generic closure `endGenericClosure k` of `K = endField k` to its
constants `endConstants k`, for a finite field `k`. Here `endConstants k` is the algebraic closure
of `k` in `endGenericClosure k`. The restriction is a continuous surjection onto the absolute
Galois group of `k`, whose kernel is the inertia group, the group fixing the maximal unramified
subextension `endUnramifiedField k`. Since the absolute Galois group of a finite field is
procyclic, the module `Langlands.Topology.OpenKernelProcyclicQuotient` then gives a continuity
criterion for representations with finite image: it suffices that an open subgroup of inertia
act trivially. This follows the classical description of `Gal(K^sep/K)`, for the henselian
discretely valued field `K = endField k` (the separable closure of `k(t)` in `k((t))`) with
finite residue field `k`, as an extension of `Gal(k^sep/k) ≅ ℤ̂` by the inertia group.

## Declarations

In the namespace `Langlands` (general Galois theory):

- `exists_dense_zpowers_of_isSepClosure K Ks`: for a finite field `K` with separable closure
  `Ks`, some `φ ∈ Gal(Ks/K)` has dense powers.
- `exists_finset_forall_mem_fixingSubgroup E`: for an intermediate field `E` of `L/K` finite
  over `K`, there is a finite set `S` such that every automorphism of `L/K` fixing `S` fixes `E`.
- `fixingSubgroup_adjoin_mem_nhds_one T`: for `L/K` integral and a finite set `T`, the
  automorphisms fixing `K(T)` form a neighbourhood of `1` in the Krull topology.

In the namespace `Langlands.Henniart.Laumon`:

- `endConstantsAlgebra k`: `endConstants k` as a `k`-algebra through `endConstantsHom k`. It is
  a local instance in this module.
- `isAlgebraic_endConstants`, `isSepClosure_endConstants`: `endConstants k` is algebraic over
  `k`. For `k` finite it is a separable closure of `k`.
- `constantsRingGalois σ` and `constantsGalois k : Gal(endGenericClosure k/endField k) →*
  Gal(endConstants k/k)`: the restriction of `σ` to the constants, with
  `constantsGalois_apply` and `strictConstantsResidue_constantsGalois` (reduction of the
  constants intertwines restriction with the residue automorphism `strictResidueGalois σ`).
- `continuous_constantsGalois`: the restriction is continuous.
- `constantsGalois_eq_one_iff`: `constantsGalois k σ = 1` if and only if `σ` fixes
  `endUnramifiedField k`.
- `constantsGalois_surjective` (for `k` finite): the restriction is surjective.
- `t2Space_constantsGalois`: `Gal(endConstants k/k)` is Hausdorff.
- `isOpen_ker_of_forall_mem_fixingSubgroup`: for `k` finite, a homomorphism `ρ` from
  `Gal(endGenericClosure k/endField k)` to a finite group has open kernel if it is trivial on
  `V ∩ I` for an open subgroup `V`, where `I` is the group fixing `endUnramifiedField k`.
- `isOpen_ker_of_forall_fixing_finset`: the same conclusion if `ρ` is trivial on the elements of
  `I` fixing a finite set `S`.

## Proofs

**Frobenius generates.** `finiteField_absoluteGaloisGroup` of weil-conjectures gives an
isomorphism of topological groups `e` from `Gal(Ks/K)` to the profinite completion of `ℤ`
sending the Frobenius `φ` to the image of `1`. The image of `ℤ` is dense in its profinite
completion (`ProfiniteGrp.ProfiniteCompletion.denseRange`), and `e⁻¹` sends it to the powers of
`φ`.

**Finite generation of fixing groups.** For `exists_finset_forall_mem_fixingSubgroup`, take `S`
the image of a `K`-basis of `E`. An automorphism fixing the basis fixes every `K`-linear
combination. For `fixingSubgroup_adjoin_mem_nhds_one`, `K(T)` is finite over `K` since `T`
consists of integral elements. The fixing subgroup of a finite subextension is open in the Krull
topology (`IntermediateField.fixingSubgroup_isOpen`).

**The constants.** `endConstants k` is algebraically closed (`isAlgClosed_endConstants` of the
module `Langlands.Correspondence.Laumon.StrictTargetTraitStructure`). It is algebraic over `k`,
since its elements are integral over `k` inside `endGenericClosure k`. An algebraically closed
algebraic extension is a separable closure. `σ` maps constants to constants
(`galois_mem_endConstants`), so restriction is defined. It is multiplicative by construction.

**Continuity.** It suffices to check continuity at `1`. A basic neighbourhood of `1` in
`Gal(endConstants k/k)` is the fixing subgroup of a finite subextension `E`
(`krullTopology_mem_nhds_one_iff`). Choose a finite set `S` of constants as above. The
automorphisms of `endGenericClosure k` fixing `S` form a neighbourhood of `1`
(`fixingSubgroup_adjoin_mem_nhds_one`), and their restrictions fix `E`.

**Kernel.** This is `mem_fixingSubgroup_endUnramifiedField_iff`: an automorphism fixes
`endUnramifiedField k` exactly when it fixes every constant.

**Surjectivity.** Transport `q ∈ Gal(endConstants k/k)` to an endomorphism `τ` of the residue
ring `strictResidueRing k` over `k` through `strictConstantsResidueEquiv k`. Every such `τ` is the
residue automorphism `strictResidueGalois σ` of some `σ` (`exists_strictResidueGalois_eq`). Then
`constantsGalois k σ = q`, because reduction of the constants is injective and intertwines the
two actions (`strictConstantsResidue_constantsGalois`).

**Open kernels.** An open subgroup of the compact group `Gal(endGenericClosure k/endField k)`
has finite index. `Langlands.isOpen_ker_of_forall_mem_ker` applies with `π = constantsGalois k`
and `φ` a generator. For a finite set `S`, the group fixing `endField k(S)` is an open subgroup
`V`. An element of `V ∩ I` fixes `S` and therefore acts trivially.
