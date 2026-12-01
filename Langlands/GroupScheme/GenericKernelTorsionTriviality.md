# Torsion in the kernel of a generically injective homomorphism over a domain

The module `Langlands.GroupScheme.GenericKernelTorsionTriviality` proves the following. Let
`φ : G ⟶ H` be a homomorphism of smooth commutative group schemes over a domain, with `G`
separated over the base, and suppose the kernel of `φ` is trivial on the generic fibre. Then
`φ` kills no nontrivial torsion point of order invertible on the base. Separatedness of `G`
is used to make the unit section of its torsion closed (step 2 of the proof below).

The result is used in `Langlands/AbelianScheme/SemiabelianModelNeronProof.lean`. There it
shows that the homomorphism from a group model of an abelian variety to its Néron model kills
no nontrivial prime-to-residue-characteristic torsion point of the special fibre.

## Results

### `isOpenImmersion_of_etale_section`

Let `p : X ⟶ Y` be an étale morphism of schemes and `s : Y ⟶ X` a section of it
(`s ≫ p = 𝟙 Y`). Then `s` is an open immersion.

The proof is by cancellation (`MorphismProperty.of_postcomp`): open immersions have the
cancellation property with respect to étale morphisms, because the diagonal of an étale
morphism is an open immersion
(`MorphismProperty.hasOfPostcompProperty_iff_le_diagonal`), and `s ≫ p = 𝟙 Y` is an open
immersion.

### `eq_one_of_range_subset_unit`

Let `M` be a monoid object in `Over S` whose unit section `η[M].left` is an open immersion, and
let `g : Y ⟶ M` be a point over a test object `Y`. If the image of `g.left` lies in the image of
the unit section, then `g = 1`.

The point factors through the open immersion as `IsOpenImmersion.lift η[M].left g.left`.
Composing with the structure morphism of `M` shows that the factor is the structure morphism
`Y.hom`, so `g.left = Y.hom ≫ η[M].left`, which is the unit point (`Hom.one_def`).

### `eq_one_of_pow_eq_one_of_comp_eq_one`

Let `V` be a domain with fraction field `K`, and write `j : Spec K ⟶ Spec V` for
`Spec.map (algebraMap V K)`. Let `G` and `H` be commutative group objects in `Over (Spec V)`
whose structure morphisms are smooth, with `G` separated over `Spec V`, and let `φ : G ⟶ H` be
a homomorphism. Assume:

- (`hgen`, trivial generic kernel) for every object `T` of `Over (Spec K)` and every point
  `a : (Over.map j).obj T ⟶ G.X`, that is, every point of `G` with values in a scheme over
  `Spec K` regarded as a scheme over `Spec V`, `a ≫ φ = 1` implies `a = 1`.

Let `m` be a natural number with `m` a unit in `V`, and let `y : Y ⟶ G.X` be a point over any
object `Y` of `Over (Spec V)` with `y ^ m = 1` and `y ≫ φ = 1`. Then `y = 1`.

No Noetherian, local or henselian hypothesis on `V` is used.

#### Proof

1. *Torsion is étale.* Let `E = torsion G m` and `F = torsion H m`
   (`Langlands/AbelianScheme/Torsion.lean`), with inclusions `ιG` and `ιF`. Since `m` is a unit
   on the base, `E` and `F` are étale over `Spec V` by
   `Langlands.GroupScheme.torsion_etale_of_smooth` (module
   `Langlands.GroupScheme.SmoothTorsionEtale`). The point `ιG ≫ φ` is `m`-torsion, so by
   `exists_torsion_lift_iff_pow` it factors as `φm ≫ ιF` for a morphism `φm : E.X ⟶ F.X`.
2. *Unit sections.* The unit sections of `E` and `F` are sections of étale morphisms, hence
   open immersions by `isOpenImmersion_of_etale_section`. `E` is separated over `Spec V`,
   because `ιG` is a closed immersion into the separated `G`, so the unit section of `E` is
   also a closed immersion (`IsClosedImmersion.of_comp`, since its composite with the
   structure morphism is the identity). Thus `O`, the set of points of `E` outside the unit
   section whose image under `φm` lies in the unit section of `F`, is open.
3. *Generic points.* Let `ξ` be the generic point `⊥` of `Spec V`. A point `z` of `E` over
   `ξ` with `φm z` in the unit section of `F` lies in the unit section of `E`. Indeed, `z` lies
   in the image of the first projection of `E ×_{Spec V} Spec K`
   (`Scheme.Pullback.range_fst`, and `ξ` is in the image of `j` by
   `Langlands.AlgebraicGeometry.ProperOfFibres.bot_mem_range_SpecMap_of_injective`). Choose a
   preimage `w` and its residue-field point
   `r = Scheme.fromSpecResidueField w`. The composite `P` of `r` with the first projection
   is a point of `E` over `Spec κ(w)`, which is a scheme over `Spec K`. All points of
   `Spec κ(w)` go to `z` (`Scheme.range_fromSpecResidueField`). So `P ≫ φm` has image in
   the unit section of `F`, and `P ≫ φm = 1` by `eq_one_of_range_subset_unit`. Then
   `(P ≫ ιG) ≫ φ = P ≫ φm ≫ ιF = 1`, so `P ≫ ιG = 1` by `hgen`, and `P = 1` because `ιG` is a
   monomorphism. Hence `z`, the image of `P`, lies in the unit section.
4. *Generization.* Every point `z` of `E` with `φm z` in the unit section of `F` lies in the
   unit section of `E`. Otherwise `z ∈ O`. Since `ξ` specializes to the image of `z` in
   `Spec V` (`PrimeSpectrum.le_iff_specializes`, as `⊥` is the least prime) and the flat
   morphism `E.X.hom` is generalizing (`Flat.generalizingMap`), some generization `z'` of `z`
   lies over `ξ`. Open sets are closed under generization, so `z' ∈ O`, contradicting step 3.
5. *Conclusion.* Since `y ^ m = 1`, `y = σ ≫ ιG` for a point `σ` of `E`
   (`exists_torsion_lift_iff_pow`). From `y ≫ φ = 1` and `ιF` being a monomorphism,
   `σ ≫ φm = 1`. So every point in the image of `σ` maps into the unit section of `F`, and by
   step 4 lies in the unit section of `E`. Then `σ = 1` by `eq_one_of_range_subset_unit`, and
   `y = 1`.

## Relation to the sources

The result plays the role of the torsion step in the proof of Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §7.4, Proposition 3 (printed pp. 182–183, PDF pp. 189–190),
registered as `bosch-lutkebohmert-raynaud-1990-neron-models`. There the base is first made
strictly henselian. Then `ₗG(R) → ₗG(K)` is injective because `G` is separated, and the
reduction maps `ₗG(R) → ₗG(k)` and `ₗA(R) → ₗA(k)` are bijective by §7.3, Proposition 3,
for the quasi-finite étale torsion schemes over a henselian base. Together with the generic
isomorphism, this makes `ₗG(k) → ₗA(k)` injective for `ℓ` prime to the residue
characteristic. The module needs no henselian base. It works with points over arbitrary test
objects and over any domain, and uses the generization argument above instead of the
reduction bijections.
