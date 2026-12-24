# Moy–Prasad Lie lattices separate the points of an apartment

Let `F` be a nonarchimedean local field, `G` an affine `F`-group scheme and
`P : ParahoricBuildingData G` a datum whose apartment axioms hold
(`hP : P.SatisfiesApartmentAxioms`). Write `A = P.Apartment`. Given proofs
`hZ`, `hU` and `hOrder` of `CentralizerModelStatement`,
`AffineRootGroupModelStatement` and `MinimalCongruentOrderStatement`, the
Moy–Prasad Lie lattices `𝔤_{x,r} = Lie(𝒢_{x,r})` of Kaletha–Prasad,
*Bruhat–Tits theory: a new approach*, §13.3, are
`L = P.lieFiltrationData hZ hU hOrder hP`. `L.lieFiltration x t` is the lattice
at a non-negative depth `t`, and `L.lieFiltrationReal x r` is the lattice at a
real depth `r`.

## Main result

`ParahoricBuildingData.eq_of_lieFiltrationReal_eq hZ hU hOrder hP`: if
`x, x' ∈ A` satisfy

    L.lieFiltrationReal x q = L.lieFiltrationReal x' q   for every rational q > 0,

then `x = x'`. Only the positive rational depths are used.

This is the apartment case of the statement that a point of the reduced
building is determined by its Moy–Prasad lattices. The building case is
`Langlands.Endoscopy.Weighted.Facet.kpLatticePoint` (module
`Langlands.Endoscopy.Weighted.FacetKPLatticePoint`). The Lean proof below goes
through the root filtrations `U_{b,x,r}` (`P.filtration x b r`) of the
apartment.

## Declarations and proof

All declarations are in the namespace
`Langlands.Geometry.Building.ParahoricBuildingData`, with the first two in
`ParahoricBuildingData.LieFiltrationData`.

**Root blocks.** For an indivisible relative root `a`, the root block
`L.rootBlockLie x a t` is the lattice `u_{a,x,t} + u_{2a,x,t}`.

- `LieFiltrationData.mem_rootBlockLie_of_mem_lieFiltration hP L x ha t hX hXa`:
  if `X ∈ 𝔤_{x,t}` and the image of `X` in the Lie algebra over `F` lies in the
  sum of the weight spaces of `a` and `2a`, then `X` is in the root block of `a`.
  Proof: fix a generic cocharacter `ν` with `⟨a, ν⟩ > 0` and list the indivisible
  roots that are positive for `ν` and those that are positive for `-ν`.
  `exists_sum_eq_of_mem_lieFiltration` writes `X` as a sum of elements of the
  negative root blocks, an element of the centralizer part, and elements of the
  positive root blocks. Subtracting `X` from the summand of the block of `a`
  gives a sum of elements of the weight spaces `{b, 2b}` and of the zero weight
  space that equals zero. By `eq_zero_of_sum_pairWeightSpace_eq_zero` every
  summand is zero. So `X` is that summand of the block of `a`.
- `LieFiltrationData.rootBlockLie_eq_of_lieFiltration_eq hP L h ha`: if
  `𝔤_{x,t} = 𝔤_{x',t}`, then the root blocks of `a` at `x` and `x'` are equal.
  An element of the block at `x` lies in `𝔤_{x,t} = 𝔤_{x',t}` and in the weight
  spaces of `a` and `2a` (`rootBlockLie_mem_pairWeightSpace`), so the previous
  lemma puts it in the block at `x'`. The other inclusion is the same argument
  with `x` and `x'` exchanged.

**Roots whose double is not a root.** Here the root block of `a` is the root
lattice `L.rootLie x a t = u_{a,x,t}` (`LieFiltrationData.rootBlockLie_of_double_not_mem`).

- `coe_rootLie_eq_image L x α h2a θ hadd hlie t`: let `θ : G(F) → Lie(G)` be
  additive on `U_a(F)` and carry every affine root group `U_ψ` with gradient `a`
  onto `L.affineRootLie ψ`. Then `u_{a,x,t} = θ(U_{a,x,t})` as sets. The image is
  an additive subgroup. The lattice `u_{a,x,t}` is the supremum of the lattices
  `L.affineRootLie ψ` with `ψ(x) ≥ t`, each of which is `θ(U_ψ) ⊆ θ(U_{a,x,t})`.
  Conversely, an element `g ≠ 1` of `U_{a,x,t}` lies in some `U_ψ` with
  `ψ(x) ≥ t` (`exists_affineRoot_of_mem_filtration`).
- `filtration_eq_of_rootLie_eq L α h2a θ hadd hinj hlie h`: if `θ` is also
  injective on `U_a(F)`, equal root lattices `u_{a,x,t} = u_{a,x',t}` give equal
  filtrations `U_{a,x,t} = U_{a,x',t}`.
- `filtration_eq_of_rootLie_eq_of_double_not_mem hZ hU hOrder hP α h2a h`: the
  same for the Moy–Prasad lattices. `θ` is the point-to-Lie map
  `P.rootPointLie` of the root group, which is additive and injective. Its
  images of the affine root groups are the affine root lattices by
  `affineRootModelLie_eq_image` and `rootModelLieImage_of_oneStabilizer` (with
  `unramifiedRootFiberOneStabilizer`).

**Multipliable roots.**

- `filtration_double_eq_of_rootBlockLie_eq hZ hU hOrder hP α h2a ht h`: if `2a`
  is a root, `t > 0`, and the root blocks of `a` at `x` and `x'` agree, then
  `U_{2a,x,t} = U_{2a,x',t}`. Take `θV` from
  `multipliableRootModelLieImageStatement_of_adaptedChart` (with
  `multipliableRootAdaptedChart unramifiedRootFiberOneStabilizer`). By
  `mem_rootBlockLie_iff`, the block at depth `t > 0` consists of the elements
  `θV g + P.doubleRootPointLie hP α h2a w` with `g ∈ U_{a,x,t}` and
  `w ∈ U_{2a,x,t}`. For `w ∈ U_{2a,x,t}` the element `θV 1 + doubleRootPointLie w`
  lies in the block at `x`, hence in the block at `x'`, so it equals
  `θV g' + doubleRootPointLie w'` with `g' ∈ U_{a,x',t}` and `w' ∈ U_{2a,x',t}`.
  Additivity of `doubleRootPointLie` then gives
  `θV g' + doubleRootPointLie (w' w⁻¹) = 0`. The disjointness clause of `θV`
  and `eq_one_of_doubleRootPointLie_eq_zero` give `w' w⁻¹ = 1`, so
  `w = w' ∈ U_{2a,x',t}`.

**Separation by the root filtrations.**

- `rootForm_vsub_le_of_filtration_eq hP β h`: if `U_{b,y,q} = U_{b,y',q}` for
  every rational `q > 0`, then `b(y' − y) ≤ 0`. Suppose `b(y' − y) > 0`. The
  derivative roots of the affine root system are the relative roots, so `b` is
  the gradient of an affine root, and `exists_le_apply` gives an affine root `θ`
  with gradient `b`, `θ(y) ≥ 0` and `U_{θ+} ≠ U_θ`. An element
  `g ∈ U_θ \ U_{θ+}` has valuation exactly `θ(y)` at `y`. Take a rational `q`
  with `θ(y) < q < θ(y) + b(y' − y)`. Since
  `U_{b,y',q} = U_{b,y,q − b(y' − y)}` (`KPApartmentData.filtration_vadd`),
  `g ∈ U_{b,y',q} = U_{b,y,q}`. So `θ(y) ≥ q`, a contradiction.
- `rootForm_vsub_eq_zero_of_filtration_eq hP β h`: under the same hypothesis,
  `b(x' − x) = 0`. Apply the previous lemma in both directions.
- `eq_of_rootForm_vsub_eq_zero h`: if every relative root vanishes on `x' − x`,
  then `x = x'`. The translation space is the quotient by `rootAnnihilator P.i`.
- `eq_of_lieFiltrationReal_eq hZ hU hOrder hP h`: the main result. It suffices
  that every relative root `β` vanishes on `x' − x`. Choose a generic
  cocharacter positive on `β`. `exists_indivisiblePositiveRoot_eq_or_double`
  gives an indivisible root `a` with `β = a` or `β = 2a`. At a positive rational
  depth `q = t`, `𝔤_{x,t} = 𝔤_{x',t}` (`lieFiltrationReal_coe`), so the root
  blocks of `a` agree.
  - If `2a` is a root, `filtration_double_eq_of_rootBlockLie_eq` gives
    `U_{2a,x,q} = U_{2a,x',q}` for all rational `q > 0`. So
    `(2a)(x' − x) = 2 · a(x' − x) = 0` (`rootForm_nsmul`), and both `a` and `2a`
    vanish on `x' − x`.
  - Otherwise `β = a`, the block of `a` is `u_{a,x,t}`, and
    `filtration_eq_of_rootLie_eq_of_double_not_mem` gives
    `U_{a,x,q} = U_{a,x',q}`, so `a(x' − x) = 0`.

## Source and scope

The lattices are the Moy–Prasad lattices of Kaletha–Prasad, *Bruhat–Tits
theory: a new approach*, §13.3, in the form `ParahoricBuildingData.lieFiltrationData`.
The proof of the separation result is the one described above, through the weight
decomposition of the lattices and the root filtrations. It does not follow a
particular proof in the literature. The theorems take the three statements `hZ`,
`hU`, `hOrder` as hypotheses, as `ParahoricBuildingData.lieFiltrationData` does.
The hypothesis of the main result uses only positive rational depths. Nothing is
stated about the lattices at depths `≤ 0` or at irrational depths.

## Sources

- T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New Approach*, New
  Mathematical Monographs 44, Cambridge University Press, 2023. §13.3.1, printed
  p. 470 (PDF p. 501), defines the lattices `𝔤_{x,r}`. §13.3.3, printed
  pp. 470–471 (PDF pp. 501–502), describes `𝔤_{x,r}` as the `𝒪`-span of `𝔷_r` and
  of the lattices `𝔲_ψ` with `ψ(x) ≥ r`. The root-block decomposition used above
  is this description.

## Provenance

Derived. The results are consequences of the Library's construction of the
Moy–Prasad lattices (`ParahoricBuildingData.lieFiltrationData`, with its root
blocks and weight-space decomposition) and of the root filtrations of the
apartment.
