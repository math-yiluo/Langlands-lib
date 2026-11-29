# Special covers through a tame level

Katz's Main Theorem (1.4.1) (Katz 1986, p. 76; in the henselian form of Laumon 1987, (2.2.2),
p. 156) says that restriction to the punctured end `η_e` is an equivalence from the special
covers of `𝔾_m` relative to `e` onto all finite étale covers of `η_e`. The module
`Langlands.Correspondence.Laumon.SpecialCoverMonodromy` reduces it to the group form
`SpecialCoverMonodromyStatement`, in terms of the local monodromy `ρ = gmLocalMonodromy k e`.
The module `Langlands.Correspondence.Laumon.WildLevelComparison` reduces that group form
further, to the tame comparison `TamePuncturedLineEquivalenceStatement`
(`Langlands.Correspondence.Laumon.TameCovers`; Laumon, Lemme (2.2.2.1), p. 157) and a new
statement `WildLevelComparisonStatement` about covers with `p`-group monodromy above the Galois
level cut out by a cover tame at `0` and `∞`. The module states `WildLevelComparisonStatement`
and does not prove it.

## Origin of the statement

Katz's proof (pp. 77–79) fixes an integer `N ≥ 1` invertible in the base field `K` and a finite
Galois extension `K'/K` containing the `N`-th roots of unity. It considers the finite étale
coverings of `𝔾_m` whose inverse image under `𝔾_m,K' → 𝔾_m,K' → 𝔾_m,K` (the `N`-th power map
followed by the extension of constants) extends to a finite étale covering of `𝔸¹_{K'}` with
`p`-group monodromy, and the coverings of the punctured neighbourhood `Spec K((T⁻¹))` of the end
whose inverse image under the corresponding map has `p`-group monodromy (the categories
`𝒮(N, K')` and `ℒ(N, K')`, p. 77). By Lemma (1.3.2), 1) ⇔ 8), p. 75, the coverings in some
`𝒮(N, K')` are the special coverings, and every covering of the punctured neighbourhood belongs
to some `ℒ(N, K')`. Katz shows that restriction `𝒮(N, K') → ℒ(N, K')` is an equivalence by
descent to Proposition (1.4.2), p. 79, the comparison of coverings of `𝔸¹_{K'}` and of its
punctured neighbourhood of `∞` with `p`-group monodromy. Katz's punctured neighbourhood is the
spectrum of a Laurent series field, and the Library's `η_e` is the spectrum of the henselian
end field `endField k`; the two fields have the same absolute Galois group
(`henselianCompletionGalois`, `Langlands.Correspondence.Laumon.CompletionGaloisProof`), hence
the same finite étale covers.

`WildLevelComparisonStatement` is a consequence of Katz's theorem, stated through monodromy
groups, which isolates the part of the theorem above a tame level. Let `X` be a finite étale
cover of `𝔾_m` tame at `0` and `∞`, and let `N = fiberKernel F X` be the group of the
automorphisms of the fibre functor `F` acting trivially on the whole fibre `F.obj X`. It is an
open normal subgroup of `π₁(𝔾_m) = Aut F`, and the action of `Aut F` on `Aut F / N` by left
translations is the fibre of a connected Galois cover `Y` of `𝔾_m`, the Galois level cut out by
`X`; the group `N` is the stabilizer of a point of that fibre, that is, the fundamental group of
`Y`. The level `Y` is again tame at `0` and `∞`. When `X` is connected and Galois, `Y` is
isomorphic to `X`. In general `Y` differs from `X`: for a connected `X` the fundamental group
of `X` is the stabilizer of one point of `F.obj X`, which contains `N` and can be larger, and
`Y` is the Galois closure of `X`. For example, over `𝔽₅` the cover `u ^ 3 = x` is connected of
degree `3` and tame at `0` and `∞`, and its Galois closure has constant field `𝔽₂₅`, the cube
roots of unity having degree `2` over `𝔽₅`; so `N` acts trivially on the fibre of the constant
cover `E` attached to `𝔽₂₅/𝔽₅`, while the inverse image of `E` to `X` itself is connected of
degree `2`. The two hypotheses of the statement are conditions over the level `Y`, not over `X`:

- in the first clause, the hypothesis that every `g ∈ N` has a power `g ^ p ^ n` acting
  trivially on `F.obj E` says that the image of `N` in the permutations of the finite set
  `F.obj E` is a `p`-group, that is, the inverse image of `E` to `Y` has `p`-group monodromy;
- write `K = endField k` and `Ω = endGenericClosure k`. The inverse image `Y ×_{𝔾_m} η_e` is a
  finite disjoint union of spectra of finite separable extensions of `K`, and its fibre at the
  geometric base point of `η_e` is the fibre of `Y`, the set `Aut F / N`, on which `Gal(Ω/K)` acts
  through `ρ`. Choose a point of that fibre, that is, a geometric point of `Y ×_{𝔾_m} η_e` over
  the base point, and let `L ⊆ Ω` be the residue field of its component. The stabilizer of the
  chosen point is `ρ⁻¹(N)`, because `N` is normal, so `ρ⁻¹(N) = Gal(Ω/L)`: it is an open normal
  subgroup of `Gal(Ω/K)`, the absolute Galois group of the finite Galois extension `L` of `K`
  (the finite group `Gal(L/K)` is the quotient of `Gal(Ω/K)` by it). In the second clause, the
  hypothesis that every `σ ∈ ρ⁻¹(N)` has a power `σ ^ p ^ n` acting trivially on `F'.obj D` says
  that the subgroup `Gal(Ω/L)` acts on the fibre of `D` through a `p`-group, that is, the inverse
  image of `D` to `Spec L` has `p`-group monodromy.

The level `Y` is dominated by one of Katz's composites. The base change of `Y` to an algebraic
closure of the constants is tame at `0` and `∞`, and each of its connected components is a
connected cover tame at `0` and `∞`, hence isomorphic to a Kummer cover `u ^ n = x` with `n`
prime to `p` (the Library's `GeometricTameKummerCofinalityStatement`; Laumon, Remarque
(1.1.3.7), p. 140). A chosen component and its isomorphism with the Kummer cover are defined
over a finite extension `K'` of the constants, which can be taken Galois and containing the
`n`-th roots of unity; this gives a morphism from `𝔾_m,K'` to `Y` through which the composite
`𝔾_m,K' → 𝔾_m,K' → 𝔾_m,K` factors. A cover with `p`-group monodromy over `Y` keeps `p`-group
monodromy over the composite. Hence a cover `E` as in the first clause lies in Katz's
`𝒮(n, K')`, formed for the end `e` (the tameness condition for specialness relative to `e` is
at `e.opposite`, and Katz's affine line is the complement of the end `e`; specialness also
requires the unique Sylow `p`-subgroup of the geometric monodromy group, which is obtained below
from Lemma (1.3.2), 1) ⇔ 8)). Indeed, the inverse image of `E` to
`𝔾_m,K'` is tame at the opposite end and has `p`-group monodromy. The image of the inertia group
of the opposite end in the monodromy group is then trivial: it is a quotient of the tame inertia
group, the wild inertia acting trivially, so its order is prime to `p`, and it is a subgroup of
a `p`-group. So the inverse image is unramified at the opposite end (the decomposition group
may still act, through the residue field) and extends over the affine line. As the special
coverings are the union of the categories `𝒮(N, K')` (Lemma (1.3.2), 1) ⇔ 8)), the cover `E` is
special relative to `e`: it is tame at `e.opposite` and its geometric monodromy group has a
unique Sylow `p`-subgroup.
In the same way a cover `D` as in the second clause lies in `ℒ(n, K')`.

The two conclusions are consequences of the equivalence, of the form used by the reduction, not
reformulations of it:

- the first conclusion matches images: for a special cover `E`, the Galois group of the end
  field has, through `ρ`, the same image in the permutations of `F.obj E` as `Aut F`; hence
  every `g`, in particular every `g ∈ N`, acts on `F.obj E` as some `ρ σ`, which is what the
  clause asserts. The equality of images follows from fullness, applied not to `E` alone but to
  an auxiliary cover. Let `Q` be the image of `Aut F` in the permutations of `F.obj E` and `H`
  the image of the Galois group. Let `Z` be the connected Galois cover whose fibre is `Q`, with
  `Aut F` acting by left translations through `Aut F → Q`. For a list `x₁, …, x_m` of the points
  of `F.obj E`, the map `q ↦ (q x₁, …, q x_m)` embeds the fibre of `Z` equivariantly in that of
  the `m`-fold product of `E`, so `Z` is a subobject of a finite product of copies of `E` and is
  special (`specialCover_prod`, `specialCover_of_mono`,
  `Langlands.Correspondence.Laumon.SpecialCoverClosure`). Let `T` be the trivial double cover, the
  coproduct of two copies of `𝔾_m`, which is special. If `H` were a proper subgroup of `Q`, the
  Galois group, acting on `Q` through `H`, would have more than one orbit, and the map sending
  one orbit to one point of the fibre of `T` and the other orbits to the other point would be a
  morphism from the restriction of `Z` to the restriction of `T` over `η_e` that is not constant
  on the fibre. By fullness it would be the restriction of a morphism `Z → T`; but `Aut F` acts
  transitively on the fibre of `Z` and trivially on that of `T`, so every morphism `Z → T` is
  constant on the fibre. Hence `H = Q`. Alternatively, the equality of images is the
  surjectivity in Katz's Corollary (1.4.7), p. 81 (the map from the Galois group of the Laurent
  series field to the quotient of `π₁(𝔾_m)` classifying the special coverings is an
  isomorphism), with `henselianCompletionGalois`;
- the second conclusion is a containment of kernels for a special witness. Essential
  surjectivity gives a special cover `E` whose restriction to `η_e` is isomorphic to `D`; then
  every `σ` such that `ρ σ` acts trivially on `F.obj E` acts trivially on `F'.obj D`. The clause
  keeps only that `E` is special and this containment, and not the isomorphism or the level of
  `E`.

In the other direction, `specialCoverMonodromy_of_wildLevelComparison` shows that these two
consequences and the tame comparison give back the group form of Katz's theorem.

## Statements

For a field `k` and an end `e`, write `F` for the fibre functor of the finite étale covers of
`𝔾_m` at `gmEndPoint k e`, `F'` for the fibre functor of the finite étale covers of
`η_e = Spec (endField k)` at `fieldGeometricPoint (endField k) (endGenericClosure k)`, `Gal` for
the Galois group of `endGenericClosure k` over `endField k`, `ρ = gmLocalMonodromy k e` and
`p = ringChar k`. The kernels `fiberKernel` are those of
`Langlands.CategoryTheory.Galois.FiberActionKernel`.

- `gmLocalMonodromy_continuous`: for a field `k`, the homomorphism `ρ : Gal → Aut F` is
  continuous.
- `mem_fixingSubgroup_endUnramifiedField_of_mem_endWildInertia`: for a field `k`, every element
  of `endWildInertia k` fixes `endUnramifiedField k`.
- `isTameCoverAt_initial`, `isTameCoverAt_coprod`: for a field `k`, the initial cover of `𝔾_m` is
  tame at every end, and the coproduct of two covers tame at an end is tame at that end.
- `isTameCoverAt_zero_and_infinity_iff`: for a field `k`, a cover `X` is tame at `.zero` and at
  `.infinity` exactly when it is tame at `e` and at `e.opposite`.
- `WildLevelComparisonStatement`: for every finite field `k` (in universe `u`), every end `e`
  and every finite étale cover `X` of `𝔾_m` tame at `.zero` and at `.infinity`:
  1. for every finite étale cover `E` of `𝔾_m` that is tame at `e.opposite` and such that every
     `g ∈ fiberKernel F X` has a power `g ^ p ^ n ∈ fiberKernel F E`, and for every
     `g ∈ fiberKernel F X`, there is `σ ∈ Gal` with `g⁻¹ * ρ σ ∈ fiberKernel F E`;
  2. for every finite étale cover `D` of `η_e` such that every `σ ∈ Gal` with
     `ρ σ ∈ fiberKernel F X` has a power
     `(fieldGaloisToAut (endField k) (endGenericClosure k) σ) ^ p ^ n ∈ fiberKernel F' D`, there
     is a special cover `E` relative to `e` such that every `σ ∈ Gal` with
     `ρ σ ∈ fiberKernel F E` satisfies
     `fieldGaloisToAut (endField k) (endGenericClosure k) σ ∈ fiberKernel F' D`.
- `exists_tame_level_of_specialCover`: let `k` be a finite field and `e` an end such that `ρ`
  maps the fixing subgroup of `endUnramifiedField k` into `gmGeometricSubgroup k (gmEndPoint k e)`.
  For every special cover `E` relative to `e` there is a cover `X` of `𝔾_m`, tame at `e` and at
  `e.opposite`, such that every `g ∈ fiberKernel F X` has a power `g ^ p ^ n ∈ fiberKernel F E`.
- `specialCoverMonodromy_of_wildLevelComparison`: `TamePuncturedLineEquivalenceStatement` and
  `WildLevelComparisonStatement` imply `SpecialCoverMonodromyStatement`.

## Proofs

- `gmLocalMonodromy_continuous`: `ρ` is the composite of `fieldGaloisToAut`, a homeomorphism
  (`fieldGaloisToAut_isHomeomorph`), and weil-conjectures' `pullbackPathHom`, which is continuous
  (`continuous_pullbackPathHom`).
- `mem_fixingSubgroup_endUnramifiedField_of_mem_endWildInertia`: the generators `endConstants k`
  of `endUnramifiedField k` are among the generators of `endTameField k`.
- `isTameCoverAt_initial`, `isTameCoverAt_coprod`: tameness at `e` says that `ρ` maps the wild
  inertia into the kernel of the action on the fibre at `gmEndPoint k e`; this kernel is `⊤` for
  the initial cover and the intersection of the two kernels for a coproduct
  (`fiberKernel_eq_top_of_isInitial`, `fiberKernel_coprod`).
- `isTameCoverAt_zero_and_infinity_iff`: by cases on `e`. The maps of the punctured ends
  `.dualZero` and `.dualInfinity` to `𝔾_m` are, by definition, those of `.zero` and `.infinity`
  (the exponents `FourierEnd.coordinateExponent` agree), so the two sides agree by definition up
  to the order of the conjunction.
- `exists_tame_level_of_specialCover`: let `t : Aut F → Perm (F.obj E)` be the action on the
  fibre, `Q` its image and `H = gmGeometricMonodromyGroup k (gmEndPoint k e) E`, the image of the
  geometric fundamental group. The geometric fundamental group is normal, so `Q` normalizes `H`;
  as `E` is special, `H` has a unique Sylow `p`-subgroup. By
  `Langlands.GroupTheory.exists_normal_subgroup_mem_iff_exists_pow` the elements of `Q` lying in
  `H` and of `p`-power order form a normal subgroup `N` of `Q`, and
  `exists_fiberKernel_eq_comap` (`Langlands.CategoryTheory.Galois.FiberKernels`) gives a cover
  `X` with `g ∈ fiberKernel F X` exactly when `t g ∈ H` and `(t g) ^ p ^ n = 1` for some `n`.
  This gives the assertion on powers and `fiberKernel F E ≤ fiberKernel F X`. By
  `fiberKernel_le_of_fiberKernel_le`, the same inclusion holds for the fibre functor at
  `gmEndPoint k e.opposite`, so `X` is tame at `e.opposite` because `E` is. For tameness at `e`,
  let `σ` be in the wild inertia. Then `σ` fixes `endUnramifiedField k`, so `ρ σ` is geometric
  and `t (ρ σ) ∈ H`. The preimage under `ρ` of `fiberKernel F E` is an open subgroup, so
  `exists_pow_mem_of_mem_endWildInertia`
  (`Langlands.Correspondence.Laumon.EndWildInertiaPGroup`) gives `n` with
  `(t (ρ σ)) ^ p ^ n = 1`. Hence `ρ σ ∈ fiberKernel F X`.
- `specialCoverMonodromy_of_wildLevelComparison`, image clause: let `E` be special and
  `g : Aut F`. The third clause of the tame comparison is the hypothesis of
  `exists_tame_level_of_specialCover`, which gives `X`, tame at `0` and `∞` by
  `isTameCoverAt_zero_and_infinity_iff`. By the second clause of the tame comparison there is
  `σ` with `g⁻¹ * ρ σ` acting trivially on all covers tame at `0` and `∞`, in particular
  `g⁻¹ * ρ σ ∈ fiberKernel F X`. The first clause of `WildLevelComparisonStatement`, applied to
  `(g⁻¹ * ρ σ)⁻¹`, gives `τ` with `g⁻¹ * ρ σ * ρ τ ∈ fiberKernel F E`, that is,
  `g⁻¹ * ρ (σ * τ) ∈ fiberKernel F E`.
- `specialCoverMonodromy_of_wildLevelComparison`, kernel clause: let `D` be a cover of `η_e` and
  `V` the open normal subgroup of the `σ ∈ Gal` acting trivially on `F'.obj D`. By the first
  clause of the tame comparison, every `σ` such that `ρ σ` acts trivially on all covers tame at
  `0` and `∞` lies in the wild inertia, hence in the open subgroup `V ⊔ endWildInertia k`. `Gal`
  is compact and the preimages under `ρ` of the kernels are closed, so
  `exists_fiberKernel_comap_subset` gives a single cover `X`, tame at `0` and `∞`, such that
  every `σ` with `ρ σ ∈ fiberKernel F X` lies in `V ⊔ endWildInertia k`. Such a `σ` is a product
  `v * w` with `v ∈ V` and `w` in the wild inertia; by `exists_pow_mem_of_mem_endWildInertia`
  some `w ^ p ^ n` lies in `V`, hence so does `σ ^ p ^ n`
  (`Langlands.GroupTheory.mul_pow_mem_of_pow_mem`). This is the hypothesis of the second clause
  of `WildLevelComparisonStatement`, whose conclusion is the kernel clause.
