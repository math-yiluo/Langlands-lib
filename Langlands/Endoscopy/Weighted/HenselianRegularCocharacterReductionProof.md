# Proof of the regular integral cocharacter from Steinberg's centralizer theorem

This module proves `HenselianFixedCosetRegularCocharacterReductionStatement`
(module `Langlands.Endoscopy.Weighted.HenselianRegularCocharacterReduction`)
as `henselianFixedCosetRegularCocharacterReduction`: the field statement
`FixedTorusCentralizerStatement` implies
`HenselianFixedCosetRegularCocharacterStatement`. It also proves one auxiliary
result over a field.

## Generic cocharacters over a field

**`dynamicCentralizer_eq_torusCentralizer_of_isGenericCocharacter`.** Let $k$
be a field, $G$ a connected reductive group over $k$, $T$ a split torus and
$i : T \to G$ a homomorphism. If a cocharacter $\nu$ of $T$ is generic for $i$
(`IsGenericCocharacter i ν`: it pairs nontrivially with every relative root of
$i$), then the centralizer of the cocharacter $\nu \circ i$ equals the
centralizer of $T$:
`Dynamic.centralizer (groupHom ν ≫ i) = torusCentralizer i`.

The inclusion $Z_G(T) \subseteq Z_G(\nu)$ is
`torusCentralizer_le_dynamicCentralizer`. For the other inclusion,
`le_torusCentralizer_of_le_dynamicCentralizer` reduces it to
$Z_G(\nu) \subseteq Z_G(c)$ for every cocharacter $c$ of $T$. This is
`dynamicCentralizer_le_of_weightSpace_zero_le`, applied with the Library's
proofs `dynamicSmooth`, `dynamicConnected`, `dynamicLie` and
`lieSubgroupEquality` of its structural hypotheses. It needs two inputs.
First, the image of $c$ lies in $Z_G(\nu)$: it lies in the image of $T$,
which lies in $Z_G(T) \subseteq Z_G(\nu)$ because $T$ is commutative.
Second, the weight-zero space of $\nu$ on the Lie algebra lies in that of $c$:
the weight-zero space of a generic cocharacter is the weight-zero space of $T$
(`weightSpace_zero_genericCocharacter`), and that is contained in the
weight-zero space of $c$ (`weightSpace_le_comp`).

## The proof of the implication

Fix the data of `HenselianFixedCosetRegularCocharacterStatement`: $R$, $K$,
$G$, $M$, $\alpha$, $D$, $i$, $N$ and `e : N.Hom M i`. Write $b$ for
`Spec.algebraMap R K`.

1. *A split maximal torus of $N$.* `strictHenselianSplitMaximalTorus` gives a
   split torus $S$ over $R$ and a closed subgroup $s : S \to N$ that is a
   maximal torus on every residue-field fibre. By
   `IntegralModel.isMaximalTorus_genericTorusMap`, its generic fibre
   $s_K : S_K \to D$ (`N.genericTorusMap S s`) is a maximal torus of $D$.
2. *Steinberg's theorem.* `FixedTorusCentralizerStatement`, applied to $K$,
   $G$, $\alpha$, $i$ and $s_K$, gives a maximal torus $t : T \to G$
   representing the centralizer of $S_K$ in $G$.
3. *A generic cocharacter.* $S_K$ is split (`IsSplitTorus.baseChange`), so
   `IsSplitTorus.exists_genericCocharacter` gives a cocharacter $\nu'$ of
   $S_K$ that is generic for $s_K \circ i$. By the auxiliary result,
   $Z_G(\nu') = Z_G(S_K)$. Base change of cocharacters of the split torus $S$
   is bijective (`IsSplitTorus.cocharacterLattice_baseChange_bijective`), so
   $\nu'$ is the base change of a cocharacter $\nu$ of $S$. The cocharacter
   of the conclusion is $\chi = s \circ \nu$.
4. *The centralizer over $R$.* `relativeTorusCentralizerReductive`, applied to
   the closed torus $s \circ e$ of $M$, gives a closed subgroup $z : Z \to M$
   representing `torusCentralizer (s ≫ e.hom)` with $Z$ reductive.
   `strictHenselianSplitMaximalTorus` gives a split torus $T'$ and a closed
   subgroup $t' : T' \to Z$ that is a maximal torus on every residue-field
   fibre. The torus of the conclusion is $t' \circ z : T' \to M$, a closed
   subgroup by `IsClosedSubgroup.comp`.
5. *The cocharacter $\lambda$.* The generic fibre of $s \circ e$, read in $G$,
   is $s_K \circ i$ (from the compatibility `e.generic_comm`). With
   `Dynamic.baseChangeCocharacter_comp` and
   `cocharacterLattice.groupHom_baseChange_dynamic`, the generic fibre
   $\lambda$ of $e \circ \chi$ is $\nu'$ followed by $s_K \circ i$. So
   $Z_G(\lambda) = Z_G(S_K)$, and it remains to show that the generic fibre
   of $t' \circ z$ represents $Z_G(S_K)$.
6. *The generic fibre of $Z$.* Base change preserves representability
   (`SubgroupFunctor.IsRepresentedBy.baseChange`) and commutes with
   centralizers of tori (`torusCentralizer_baseChange`). Transport along
   `M.genericIso` (`SubgroupFunctor.IsRepresentedBy.comp_iso`,
   `torusCentralizer_eq_comap_of_mono`) then shows that $Z_K \to G$ also
   represents $Z_G(S_K)$.
7. *Comparison with $T$.* $T \to G$ and $Z_K \to G$ represent the same
   subgroup functor. The factorizations through each other
   (`SubgroupFunctor.IsRepresentedBy.factorHom`) are inverse isomorphisms
   $\varphi : T \cong Z_K$, by `SubgroupFunctor.IsRepresentedBy.hom_ext`.
8. *The maximal torus $T'_K$.* By `IsFibrewiseMaximalTorus.fieldPoint`, the
   generic fibre $t'_K : T'_K \to Z_K$ is a maximal torus of $Z_K$. The torus
   $T$, embedded by $\varphi$, is a closed subgroup of $Z_K$
   (`IsClosedSubgroup.of_iso`) through which $t'_K$ factors as
   $\varphi^{-1} \circ t'_K$. Maximality makes $\varphi^{-1} \circ t'_K$ an
   isomorphism $T'_K \cong T$.
9. *Conclusion.* The generic fibre of $t' \circ z$, read in $G$, is this
   isomorphism followed by $t$. Its range is that of $t$
   (`SubgroupFunctor.range_iso_comp`), which is $Z_G(S_K)$. It is a
   monomorphism as the composite of an isomorphism and the monomorphism $t$.

The proof uses the field statement only at the fraction field $K$.
